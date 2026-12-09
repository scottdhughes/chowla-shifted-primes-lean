import WeightedDefs
import SqTwistDefs
import Cof2PlanB

/-!
# Frozen definitions for SqModel (the paper, Lemma lem:model for `f = b`: lines 383-393, with `v_w` of
lines 376-380; proof lines 395-409)

Imports the frozen `WeightedDefs` (namespace `Weighted`; through it the chain: `Cof2.Lw`, `Rough.cZ`, `Mob.atInt`,
`TypeI.TypeIBody`, `TypeI.ApBody`, `EngineAsm.VIn`, `Trunc.BrunBody`, `Trunc.DCClass`, `Trunc.DCMoment`,
`Mob.VThree`), the frozen `SqTwistDefs` (namespace `Sq`: `b`, `BTwistBody`, `DensityBody`, `BSumBody`) and the plan
files `Cof2Plan`, `Cof2PlanB` of Cofactor2, unchanged (namespaces `Cof2Plan`, `Cof2PlanB`: the model as a
Type I form `Wmod`, the sums `Sn`, `TI`, `MT`, and the audited statements `T12TypeI`, `ModelTypeI`, `PrimeBounds`).
Only definitions; no proofs. `L = log x`, `𝔞 = 1`, `𝔯 = rad(2ν)`.

* `vw ν w N` : `v_w(N) = c(w) ∏_{p ≤ w, p ∤ 𝔯N} (1 − 1/(p − 1))`, `c(w) = Rough.cZ w = ∏_{q ≤ w} q/(q − 1)` (lines 377-379).
 A prime `p ∤ 2ν` is odd, so every factor lies in `[1/2, 1)`.
* `SqModelBody` : the first statement of Lemma lem:model for `f = b`, with the error `x L^{−3/4+η}` of its last
 sentence (line 392): for `0 < η < 1/2`, `ν ≠ 0` there are `B1`, `K`, `x0` such that for `x ≥ x0` and
 `L^{B1} ≤ w ≤ exp(L^{1/2})`
 `|∑_{n ≤ x} Λ_w(n) b(n+ν) − ∑_{n ≤ x, (n, 2ν) = 1} b(n+ν) v_w(n+ν)| ≤ K x L^{−3/4+η}`.
 Both sums run over `1 ≤ n ≤ x`, and terms with `n + ν ≤ 0` are omitted (`Mob.atInt`). The paper writes the model
 sum over `N ≤ x + ν` with `(N − ν, 𝔯) = 1`; with `N = n + ν` this is the same sum except for the at most `|ν|`
 integers `1 ≤ N ≤ ν` (when `ν > 0`), each contributing at most `c(w)`. `B1` is taken after `η` and `ν`.
* `MainSqModel` : the target. Its hypotheses are statements of earlier stages, each audited (proved, some
 from literature inputs): Lemma lem:typeI and (eq:ap), (U1); from Cofactor2 the Type I evaluation with
 `R0 = L^{B1}` for the model weight (`Cof2Plan.T12TypeI`, fourth part), the model as a truncated Type I form
 (`Cof2PlanB.ModelTypeI`) and two Mertens bounds (`Cof2Plan.PrimeBounds`); Lemma lem:brun, the two facts on `d_C`,
 `V = log c + o(1)`; and from SqTwist the twisted sums of `b`, the density condition for `b` and the
 prime-sum bound for `b`.
* Pins: `VwBounds`, `VwVals`, `VwFactor` (the form `v_w(N) = v_w(1) ∏_{p ∣ N, p ≤ w, p ∤ 2ν} (p−1)/(p−2)` of
 lines 416-420).
-/

namespace SqModel

open Finset

/-- `v_w(N) = c(w) ∏_{p ≤ w, p ∤ 2νN} (1 − 1/(p − 1))` (lines 377-379, `𝔞 = 1`, `𝔯 = rad(2ν)`). -/
noncomputable def vw (ν : ℤ) (w : ℝ) (N : ℕ) : ℝ :=
  Rough.cZ w * ∏ p ∈ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ N),
    (1 - 1 / ((p : ℝ) - 1))

/-- `b` with complex values. -/
noncomputable def bC (n : ℕ) : ℂ := ((Sq.b n : ℝ) : ℂ)

/-- `b(N) v_w(N)` with complex values. -/
noncomputable def bv (ν : ℤ) (w : ℝ) (N : ℕ) : ℂ := ((Sq.b N * vw ν w N : ℝ) : ℂ)

/-- Lemma lem:model, first statement, for `f = b`, with the error term of line 392. -/
def SqModelBody : Prop :=
  ∀ (η : ℝ) (ν : ℤ), 0 < η → η < 1 / 2 → ν ≠ 0 →
    ∃ B1 K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ,
      Real.log x ^ B1 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt bC ((n : ℤ) + ν) -
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
            Mob.atInt (bv ν w) ((n : ℤ) + ν)‖ ≤
        K * x * Real.log x ^ (-(3 / 4 : ℝ) + η)

/-- TARGET: Lemma lem:model for `f = b` (first statement, error `x L^{−3/4+η}`) from audited statements. -/
def MainSqModel : Prop :=
  TypeI.TypeIBody → TypeI.ApBody → EngineAsm.VIn → Cof2Plan.T12TypeI → Cof2PlanB.ModelTypeI → Cof2Plan.PrimeBounds →
    Trunc.BrunBody → Trunc.DCClass → Trunc.DCMoment → Mob.VThree →
    Sq.BTwistBody → Sq.DensityBody → Sq.BSumBody → SqModelBody

/-- PIN: `0 ≤ v_w(N) ≤ c(w)`, every `ν`, `w`, `N`. -/
def VwBounds : Prop :=
  ∀ (ν : ℤ) (w : ℝ) (N : ℕ), 0 ≤ vw ν w N ∧ vw ν w N ≤ Rough.cZ w

/-- PIN: values. `c(3) = 3`, `c(5) = 15/4`; `v_3(1) = 3/2`, `v_3(3) = 3` at `ν = 1`; `v_5(1) = 45/16`,
`v_5(5) = 15/4` at `ν = 3` (the prime `3` divides `2ν`); `v_5(1) = 45/32`, `v_5(15) = 15/4` at `ν = 1`. -/
def VwVals : Prop :=
  Rough.cZ 3 = 3 ∧ Rough.cZ 5 = 15 / 4 ∧
  vw 1 3 1 = 3 / 2 ∧ vw 1 3 3 = 3 ∧ vw 3 5 1 = 45 / 16 ∧ vw 3 5 5 = 15 / 4 ∧
  vw 1 5 1 = 45 / 32 ∧ vw 1 5 15 = 15 / 4

/-- PIN: the multiplicative form of lines 416-420:
`v_w(N) = v_w(1) ∏_{p ∣ N, p ≤ w, p ∤ 2ν} (p − 1)/(p − 2)` for `N ≥ 1`. -/
def VwFactor : Prop :=
  ∀ (ν : ℤ) (w : ℝ) (N : ℕ), 1 ≤ N →
    vw ν w N = vw ν w 1 *
      ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))

end SqModel
