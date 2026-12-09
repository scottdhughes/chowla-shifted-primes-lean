import Mathlib
import ModuliDefs
import BVDefs

/-!
# Frozen definitions for Sharp (the paper, Proposition prop:sharp, lines 94-96; proof at lines 294-304)

Imports Mathlib and the frozen `ModuliDefs` (the model `Moduli.Lw`, `Moduli.DyadicIn`, `Moduli.BandEst`, and through
it `FundLemmaDefs` for `FundLemma.Lower`) and `BVDefs` (`BV.BVIn`). Only definitions; no proofs. `L = log x`.

The conclusions.
* `atInt f m` : the value of `f` at the integer `m`, and `0` when `m ≤ 0` (line 64: terms in which a function is
 evaluated at a nonpositive integer are omitted from all sums). The same text as `Mob.atInt` of the chain.
* `SignMult f` : `f : ℕ → {±1}` is multiplicative: `f 1 = 1`, `f (m n) = f m · f n` for coprime `m, n`, and every
 value is `1` or `-1`. (It implies `Mob.MultD f` of the chain.)
* `mobSum f ν x = ∑_{n ≤ x} μ(n) f(n + ν)`: the sum of Theorem thm:mobius with `g = μ` and the forms `n`, `n + ν`.
* `cramDiff f w ν x = ∑_{p ≤ x} (log p) f(p + ν) − ∑_{n ≤ x} Λ_w(n) f(n + ν)`: the difference of the two sides of
 Theorem thm:cramer with `𝔞 = 1`; `Λ_w = Moduli.Lw w` (the same function as `Cof2.Lw w` of the chain).
* `Body1` : the first sentence of prop:sharp. For every integer `ν ≠ 0` there are `c > 0` and `x0` such that for
 every `x ≥ x0` there is a multiplicative `f : ℕ → {±1}` (it depends on `x`) with `∑_{n ≤ x} μ(n) f(n+ν) ≥ c x / L`.
* `Body2` : the second sentence. For every EVEN integer `ν ≠ 0` there are `c > 0` and `x0` such that for every
 `x ≥ x0` and every real `w ≤ exp(L^{1/2})` there is a multiplicative `f : ℕ → {±1}` (it depends on `x` and `w`)
 with `|cramDiff f w ν x| ≥ c x / L`.

Difference from the printed statement, deliberate: the printed second sentence is for `w` "in the range of Theorem
thm:cramer", `L^{B_0} ≤ w ≤ exp(L^{1/2})` with the absolute `B_0` of that theorem. `Body2` has NO lower limit on `w`
(for `w < 2` the model is `Λ_w = 1`), so it contains the printed sentence for every value of `B_0`.

The hypotheses of the targets. Each is the text of a statement that is already kernel-checked outside this stage
(the top-level audit composes them at the audit); none is to be proved here.
* `BV.BVIn` : the Bombieri-Vinogradov theorem (`BVDefs`).
* `FundLemma.Lower` : the lower bound of the fundamental lemma of sieve theory (`FundLemmaDefs`).
* `Moduli.DyadicIn` : at least `c y / log y` primes in `(y, 2y]` for `y ≥ y0`.
* `Moduli.BandEst` : `|∑_{p ∈ band c w} 1/p − log c| ≤ C / w` for `c ≥ 1`, `w ≥ log 2`.

Targets: `Main1 := BV.BVIn → Moduli.DyadicIn → Body1`,
`Main2 := BV.BVIn → FundLemma.Lower → Moduli.DyadicIn → Moduli.BandEst → Body2`.
-/

namespace Sharp

open Finset

/-- The value at an integer; `0` at nonpositive integers (line 64). -/
def atInt (f : ℕ → ℂ) (m : ℤ) : ℂ := if 0 < m then f m.toNat else 0

/-- Multiplicative with values `1` and `-1`. -/
def SignMult (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) ∧ ∀ n : ℕ, f n = 1 ∨ f n = -1

/-- `∑_{n ≤ x} μ(n) f(n + ν)`. -/
noncomputable def mobSum (f : ℕ → ℂ) (ν : ℤ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * atInt f ((n : ℤ) + ν)

/-- `∑_{p ≤ x} (log p) f(p + ν) − ∑_{n ≤ x} Λ_w(n) f(n + ν)`. -/
noncomputable def cramDiff (f : ℕ → ℂ) (w : ℝ) (ν : ℤ) (x : ℝ) : ℂ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * atInt f ((p : ℤ) + ν) -
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((Moduli.Lw w n : ℝ) : ℂ) * atInt f ((n : ℤ) + ν)

/-- Proposition prop:sharp, first sentence (lines 94-95). -/
def Body1 : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∃ f : ℕ → ℂ, SignMult f ∧
    c * x / Real.log x ≤ (mobSum f ν x).re

/-- Proposition prop:sharp, second sentence (lines 95-96), for every `w ≤ exp(L^{1/2})`. -/
def Body2 : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ,
    w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) → ∃ f : ℕ → ℂ, SignMult f ∧
      c * x / Real.log x ≤ ‖cramDiff f w ν x‖

/-! ## Targets and pins -/

/-- The first sentence of prop:sharp from the Bombieri-Vinogradov theorem and the primes of dyadic intervals. -/
def Main1 : Prop := BV.BVIn → Moduli.DyadicIn → Body1

/-- The second sentence of prop:sharp from the Bombieri-Vinogradov theorem and three classical facts. -/
def Main2 : Prop := BV.BVIn → FundLemma.Lower → Moduli.DyadicIn → Moduli.BandEst → Body2

/-- Pin on `SignMult`: the constant `1` and `n ↦ (-1)^{v_2(n)}` are multiplicative sign functions; the function
that is `-1` at `2` only is not (`f(6) ≠ f(2) f(3)`); the constant `-1` is not (`f(1) ≠ 1`); `μ` is not (`μ(4) = 0`). -/
def SignPin : Prop :=
  SignMult (fun _ => 1) ∧ SignMult (fun n => (-1 : ℂ) ^ padicValNat 2 n) ∧
    ¬ SignMult (fun n => if n = 2 then -1 else 1) ∧ ¬ SignMult (fun _ => -1) ∧
    ¬ SignMult (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ))

/-- Pin on `mobSum`. `∑_{n ≤ 10} μ(n) = -1`, `∑_{n ≤ 9} μ(n) = -2` (the end is included), the height is rounded
down. A negative shift: for `ν = -3`, `x = 5` only `n = 4, 5` are counted (`n ≤ 3` gives `n + ν ≤ 0`, omitted,
including `n + ν = 0`): `μ(4) + μ(5) = -1`. The argument of `f` is `n + ν`: with `f = 1_{m = 7}`, `ν = 2` picks
`n = 5` (`μ = -1`) and `ν = -3` picks `n = 10` (`μ = 1`). -/
def MobPin : Prop :=
  mobSum (fun _ => 1) 1 10 = -1 ∧ mobSum (fun _ => 1) 1 9 = -2 ∧ mobSum (fun _ => 1) 1 (21 / 2) = -1 ∧
    mobSum (fun _ => 1) (-3) 5 = -1 ∧
    mobSum (fun m => if m = 7 then 1 else 0) 2 10 = -1 ∧ mobSum (fun m => if m = 7 then 1 else 0) (-3) 10 = 1

/-- Pin on `cramDiff`, `f = 1` unless said. The primes `p ≤ 9` give `log 210`. `w = 2`: `Λ_2 = 2 · 1[n odd]`
(`p ≤ w` is included), five odd `n ≤ 9`. `w = 3/2`: `Λ_w = 1`. `w = 3`, `x = 10`: `Λ_3 = 3` at `n = 1, 5, 7`.
A negative shift, `ν = -5`, `x = 10`, `w = 2`: the prime `7` and the odd `n = 7, 9` (`n ≤ 5` omitted, including
`n + ν = 0` at the prime `5`). The argument of `f` is `n + ν`: with `f = 1_{m = 7}`, `ν = 2` picks `n = 5` (prime,
odd) and `ν = -2` picks `n = 9` (not prime, odd). -/
def CramPin : Prop :=
  cramDiff (fun _ => 1) 2 1 9 = ((Real.log 210 - 10 : ℝ) : ℂ) ∧
    cramDiff (fun _ => 1) (3 / 2) 1 9 = ((Real.log 210 - 9 : ℝ) : ℂ) ∧
    cramDiff (fun _ => 1) 3 1 10 = ((Real.log 210 - 9 : ℝ) : ℂ) ∧
    cramDiff (fun _ => 1) 2 (-5) 10 = ((Real.log 7 - 4 : ℝ) : ℂ) ∧
    cramDiff (fun m => if m = 7 then 1 else 0) 2 2 10 = ((Real.log 5 - 2 : ℝ) : ℂ) ∧
    cramDiff (fun m => if m = 7 then 1 else 0) 2 (-2) 10 = -2

end Sharp
