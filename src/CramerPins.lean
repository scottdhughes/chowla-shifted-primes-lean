import CramerDefs

/-!
# Pins for Cramer (the paper, Theorem thm:cramer, lines 87-92; the goal's step 2). Statements only.

Imports the frozen `CramerDefs` (namespace `Cramer`) by name, and through it `Cof2Defs` (`Cof2.Lw`), `RoughDefs`
(`Rough.cZ`), `MsDefs` (`ArcsMS.RZ`) and `MobDefs` (`Mob.MultD`, `Mob.atInt`). Closed `Prop`s only: no new
definition, no proof. Every name below is frozen or Mathlib's:
`Cof2.Lw w n = Rough.cZ w * ArcsMS.RZ w n`; `Rough.cZ Z = ∏_{p ∈ (Icc 1 ⌊Z⌋₊).filter Prime} p/(p-1)`;
`ArcsMS.RZ Z d = 1` if every `p ∈ d.primeFactors` has `Z < p`, else `0`; `Mob.atInt f m = f m.toNat` if `0 < m`,
else `0`; `Mob.MultD f` : `f 1 = 1`, `f (m * n) = f m * f n` for coprime `m, n`, and `‖f n‖ ≤ 1`.

The two sums of `Cramer.CramerBody` are copied character for character from CramerDefs.lean (the two sums inside
the norm), with binders `x fa ν f w` of the same types as there (`ℝ`, `ℕ`, `ℤ`, `ℕ → ℂ`, `ℝ`); the data are fixed
by equations among the hypotheses. Each such hypothesis list is satisfiable (take the stated values).

* `Lw21`, `Lw35`, `Lw36` : `Λ_2(1) = 2`, `Λ_3(5) = 3`, `Λ_3(6) = 0`.
* `LeftTen` : `CramerBody` at `x = 10`, `fa = 1`, `ν = 1`, `w = 3`, `f = 1`. The primes up to `10` are
 `2, 3, 5, 7`, every argument `p + 1` is positive and `f = 1`, so the prime sum is `log 2 + log 3 + log 5 + log 7`
 (`= log 210`); `Λ_3(n) = 3` for `n ∈ {1, 5, 7}` and `0` for the other `n ∈ [1, 10]`, so the model sum is `9`;
 the left side (the norm of the difference) is `9 - (log 2 + log 3 + log 5 + log 7)`.
* `OddMultD` : the indicator of the odd numbers, `fun n : ℕ => if n % 2 = 1 then (1 : ℂ) else 0`, is `Mob.MultD`.
* `OddSums` : at that `f` and `x = 10`, `fa = 1`, `ν = 1`, `w = 3`: the prime sum is `log 2` (`p + 1` is odd only
 for `p = 2`) and the model sum is `0` (`n + 1` is even for `n ∈ {1, 5, 7}`).
* `DefsPins` : readings that the six pins above leave open.
 (d1) `Mob.atInt` at nonpositive arguments (`0`) and at positive naturals (`f n`): every argument in the six pins
 is positive.
 (d2) `Mob.MultD`: the constant `1` and Mathlib's `μ` (cast to `ℂ`) are `MultD`, and `μ 4 ≠ μ 2 * μ 2`, so `MultD`
 is multiplicativity, not complete multiplicativity (the odd indicator is completely multiplicative); the
 function `n ↦ n` is not `MultD` (the bound `‖f n‖ ≤ 1` bites) and `n ↦ 1_{n ≤ 3}` is not `MultD`
 (multiplicativity bites: `f 6 = 0 ≠ f 2 * f 3`).
 (d3) `Cof2.Lw` at a non-integer `w` (the floor in `cZ`, the real comparison in `RZ`): `Λ_{5/2}(3) = 2`; and the
 strict inequality of `RZ` at a prime `p = w`: `Λ_3(3) = 0`.
 (d4) The summation range of `CramerBody` at a non-integer `x` (the floor): `Icc 1 ⌊21/2⌋₊ = Icc 1 10`.
 (d5) `CramerBody` at `x = 11`, `fa = 2`, `ν = -2`, `w = 3`, `f = 1`: the dilation, `Mob.atInt` at the argument
 `2 * 1 - 2 = 0` inside the model sum, and the closed endpoint `p = n = 11` (prime, and `Λ_3(11) = 3`). Prime sum
 `log 2 + log 3 + log 5 + log 7 + log 11` (arguments `2, 4, 8, 12, 20`), model sum `9` (`n = 1` is omitted,
 `n = 5, 7, 11` give `3` each), left side `9 - (log 2 + log 3 + log 5 + log 7 + log 11)`.
-/

namespace CramerPins

open Finset

/-- `Λ_2(1) = 2`. -/
def Lw21 : Prop := Cof2.Lw 2 1 = 2

/-- `Λ_3(5) = 3`. -/
def Lw35 : Prop := Cof2.Lw 3 5 = 3

/-- `Λ_3(6) = 0`. -/
def Lw36 : Prop := Cof2.Lw 3 6 = 0

/-- The two sums and the left side of `Cramer.CramerBody` at `x = 10`, `fa = 1`, `ν = 1`, `w = 3`, `f = 1`. -/
def LeftTen : Prop :=
  ∀ (x : ℝ) (fa : ℕ) (ν : ℤ) (f : ℕ → ℂ) (w : ℝ),
    x = 10 → fa = 1 → ν = 1 → w = 3 → f = (fun _ : ℕ => (1 : ℂ)) →
    (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (p : ℤ) + ν)) =
      ((Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 : ℝ) : ℂ) ∧
    (∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)) = 9 ∧
    ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (p : ℤ) + ν) -
          ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ =
      9 - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7)

/-- The indicator of the odd numbers is multiplicative with values in the unit disc. -/
def OddMultD : Prop := Mob.MultD (fun n : ℕ => if n % 2 = 1 then (1 : ℂ) else 0)

/-- At the indicator of the odd numbers, `x = 10`, `fa = 1`, `ν = 1`, `w = 3`: the prime sum of
`Cramer.CramerBody` is `log 2` and its model sum is `0`. -/
def OddSums : Prop :=
  ∀ (x : ℝ) (fa : ℕ) (ν : ℤ) (f : ℕ → ℂ) (w : ℝ),
    x = 10 → fa = 1 → ν = 1 → w = 3 → f = (fun n : ℕ => if n % 2 = 1 then (1 : ℂ) else 0) →
    (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (p : ℤ) + ν)) = ((Real.log 2 : ℝ) : ℂ) ∧
    (∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)) = 0

/-- Readings the six pins above leave open: `Mob.atInt` at nonpositive arguments, the class `Mob.MultD`,
`Cof2.Lw` at a non-integer `w` and at `p = w`, the floor in the range of `Cramer.CramerBody`, and its two sums at
`x = 11`, `fa = 2`, `ν = -2`. -/
def DefsPins : Prop :=
  (∀ (f : ℕ → ℂ) (m : ℤ), m ≤ 0 → Mob.atInt f m = 0) ∧
  (∀ (f : ℕ → ℂ) (n : ℕ), 1 ≤ n → Mob.atInt f (n : ℤ) = f n) ∧
  Mob.MultD (fun _ : ℕ => (1 : ℂ)) ∧
  Mob.MultD (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) ∧
  ((ArithmeticFunction.moebius 4 : ℤ) : ℂ) ≠
    ((ArithmeticFunction.moebius 2 : ℤ) : ℂ) * ((ArithmeticFunction.moebius 2 : ℤ) : ℂ) ∧
  ¬ Mob.MultD (fun n : ℕ => (n : ℂ)) ∧
  ¬ Mob.MultD (fun n : ℕ => if n ≤ 3 then (1 : ℂ) else 0) ∧
  Cof2.Lw (5 / 2) 3 = 2 ∧ Cof2.Lw 3 3 = 0 ∧
  (∀ x : ℝ, x = 21 / 2 → Icc 1 ⌊x⌋₊ = Icc 1 10) ∧
  (∀ (x : ℝ) (fa : ℕ) (ν : ℤ) (f : ℕ → ℂ) (w : ℝ),
    x = 11 → fa = 2 → ν = -2 → w = 3 → f = (fun _ : ℕ => (1 : ℂ)) →
    (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (p : ℤ) + ν)) =
      ((Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 : ℝ) : ℂ) ∧
    (∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)) = 9 ∧
    ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (p : ℤ) + ν) -
          ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ =
      9 - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11))

end CramerPins
