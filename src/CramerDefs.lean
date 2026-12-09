import Cof2Defs
import MobDefs

/-!
# Frozen definitions for Cramer (the paper, Theorem thm:cramer: lines 85-90, proof lines 245-276)

Imports by name the frozen `Cof2Defs` (the model `Cof2.Lw`, the second bound of (eq:cofactorg) `Cof2.Cof2Body`)
and `MobDefs` (`Mob.MultD`, `Mob.atInt`, `Mob.VThree`). Only definitions; no proofs. `L = log x`.

* `CramerBody` : Theorem thm:cramer. There is an absolute `B_0` such that for fixed `0 < η < 1/2`, `𝔞 ≥ 1` and
 `ν ≠ 0` there are `C`, `x_0` with: for `x ≥ x_0`, every multiplicative `f : ℕ → 𝔻` (it may depend on `x`) and
 every `w` with `L^{B_0} ≤ w ≤ exp(L^{1/2})`,
 `|∑_{p ≤ x} (log p) f(𝔞p + ν) − ∑_{n ≤ x} Λ_w(n) f(𝔞n + ν)| ≤ C x L^{−1/2+η}`;
 terms with a nonpositive argument are omitted (line 64).
* `Main := Cof2.Cof2Body → Mob.VThree → CramerBody` : the target.
-/

namespace Cramer

open Finset

/-- Theorem thm:cramer (lines 85-90). -/
def CramerBody : Prop :=
  ∃ B0 : ℝ, ∀ (η : ℝ) (fa : ℕ) (ν : ℤ), 0 < η → η < 1 / 2 → 1 ≤ fa → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (f : ℕ → ℂ) (w : ℝ), Mob.MultD f →
      Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (p : ℤ) + ν) -
          ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)

/-- Theorem thm:cramer from the second bound of (eq:cofactorg) and the band estimate. -/
def Main : Prop := Cof2.Cof2Body → Mob.VThree → CramerBody

end Cramer
