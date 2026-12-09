import TwoDefs

/-!
# Pins for Two (the paper, Corollary cor:two; the goal's step 2). Statements only; no proofs.

Imports the frozen `TwoDefs` (namespace `Two`; through it `MobDefs` and its chain) by name. Closed `Prop`s only:
no new shared definition, no proof. Every name below is frozen or Mathlib's: `Two.lam`, `Two.mu`, `Mob.MultD`,
`Mob.atInt`, `ArithmeticFunction.liouville`, `ArithmeticFunction.moebius` (both `ℤ`-valued), `Squarefree`.
The finite pins copy the filter of `Two.SignLamBody` / `Two.SignMuBody` and the summand of `Two.PairBody`
character for character, with `x`, `ν`, `e1`, `e2`, `a1`, `a2`, `b1`, `b2` bound with the types they have there
and fixed by equations.

* `MultDLamMu` : `Two.lam` and `Two.mu` are `Mob.MultD`, and each is `-1` at every prime; `λ 4 = 1`, `μ 4 = 0`,
 and both vanish at `0` (so the two functions are the ones meant, and they differ).
* `LamUnit` : `liouville n = 1 ∨ liouville n = -1` (in `ℤ`) and `Two.lam n = 1 ∨ Two.lam n = -1` (in `ℂ`) for
 every `n ≥ 1`; `liouville 0 = 0`, so the range `n ≥ 1` cannot be dropped.
* `AtIntPin` : for every `h`, `Mob.atInt h m = 0` for `m ≤ 0` and `Mob.atInt h m = h m.toNat` for `m > 0`;
 `Mob.atInt h n = h n` at a natural `n ≥ 1`; the values at `0`, `-3`, `5`.
* `SignLamSets` : the counted set of `Two.SignLamBody` at `x = 10`, `e1 = e2 = 1`: `{9}` for `ν = 1`, `{4, 9}`
 for `ν = -3`.
* `SignMuSets` : the counted set of `Two.SignMuBody` at `x = 10`, `e1 = e2 = 1`: empty for `ν = 1` and for
 `ν = -3`; the squarefree set of its main term at `x = 10`: `{1, 2, 5, 6, 10}` for `ν = 1`, `{5, 6, 10}` for
 `ν = -3`.
* `DefsPins` : readings the five pins above leave open. (i) The sum of `Two.PairBody` at `x = 10`: for
 `h = Two.lam` and forms `(a1, a2, b1, b2) = (1, 1, 0, 1), (1, 1, 0, -3), (2, 1, -1, 0)` it is `-4, 1, -2`; for
 `h = Two.mu` it is `-3, -1, 2`. (ii) At the proportional forms `(1, 2, 0, 0)` (`n` and `2n`) the hypothesis
 `a1 b2 ≠ a2 b1` of `Two.PairBody` fails, and there the `λ`-sum at `x = 10` is `-10 = -⌊x⌋`. (iii) The counted
 set of `Two.SignMuBody` at `x = 10`, `e1 = 1`, `e2 = -1`: `{1, 6, 10}` for `ν = 1`, `{6, 10}` for `ν = -3` (the
 sets at `e1 = e2 = 1` are empty, so they cannot tell the filter from one that is always empty).
-/

namespace TwoPins

open Finset

/-- `λ` and `μ` are multiplicative with values in the unit disc, and `-1` at every prime. -/
def MultDLamMu : Prop :=
  Mob.MultD Two.lam ∧ Mob.MultD Two.mu ∧
  (∀ p : ℕ, p.Prime → Two.lam p = -1 ∧ Two.mu p = -1) ∧
  Two.lam 4 = 1 ∧ Two.mu 4 = 0 ∧ Two.lam 0 = 0 ∧ Two.mu 0 = 0

/-- `λ(n) = ±1` for `n ≥ 1`, for Mathlib's `liouville` and for `Two.lam`; `λ(0) = 0`. -/
def LamUnit : Prop :=
  (∀ n : ℕ, 1 ≤ n → ArithmeticFunction.liouville n = 1 ∨ ArithmeticFunction.liouville n = -1) ∧
  (∀ n : ℕ, 1 ≤ n → Two.lam n = 1 ∨ Two.lam n = -1) ∧
  ArithmeticFunction.liouville 0 = 0

/-- `atInt h m` is `0` at nonpositive integers and `h m.toNat` at positive ones. -/
def AtIntPin : Prop :=
  (∀ (h : ℕ → ℂ) (m : ℤ), m ≤ 0 → Mob.atInt h m = 0) ∧
  (∀ (h : ℕ → ℂ) (m : ℤ), 0 < m → Mob.atInt h m = h m.toNat) ∧
  (∀ (h : ℕ → ℂ) (n : ℕ), 1 ≤ n → Mob.atInt h (n : ℤ) = h n) ∧
  (∀ h : ℕ → ℂ, Mob.atInt h 0 = 0 ∧ Mob.atInt h (-3) = 0 ∧ Mob.atInt h 5 = h 5)

/-- The counted set of `Two.SignLamBody` at `x = 10`, `e1 = e2 = 1`, `ν = 1` and `ν = -3`. -/
def SignLamSets : Prop :=
  (∀ (x : ℝ) (ν e1 e2 : ℤ), x = 10 → ν = 1 → e1 = 1 → e2 = 1 →
    (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ArithmeticFunction.liouville n = e1 ∧ 0 < (n : ℤ) + ν ∧
      ArithmeticFunction.liouville ((n : ℤ) + ν).toNat = e2) = {9}) ∧
  (∀ (x : ℝ) (ν e1 e2 : ℤ), x = 10 → ν = -3 → e1 = 1 → e2 = 1 →
    (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ArithmeticFunction.liouville n = e1 ∧ 0 < (n : ℤ) + ν ∧
      ArithmeticFunction.liouville ((n : ℤ) + ν).toNat = e2) = {4, 9})

/-- The counted set of `Two.SignMuBody` at `x = 10`, `e1 = e2 = 1`, `ν = 1` and `ν = -3`, and the squarefree set
of its main term at the same `x` and `ν`. -/
def SignMuSets : Prop :=
  (∀ (x : ℝ) (ν e1 e2 : ℤ), x = 10 → ν = 1 → e1 = 1 → e2 = 1 →
    (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ArithmeticFunction.moebius n = e1 ∧ 0 < (n : ℤ) + ν ∧
      ArithmeticFunction.moebius ((n : ℤ) + ν).toNat = e2) = ∅) ∧
  (∀ (x : ℝ) (ν e1 e2 : ℤ), x = 10 → ν = -3 → e1 = 1 → e2 = 1 →
    (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ArithmeticFunction.moebius n = e1 ∧ 0 < (n : ℤ) + ν ∧
      ArithmeticFunction.moebius ((n : ℤ) + ν).toNat = e2) = ∅) ∧
  (∀ (x : ℝ) (ν : ℤ), x = 10 → ν = 1 →
    (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Squarefree n ∧ 0 < (n : ℤ) + ν ∧
      Squarefree ((n : ℤ) + ν).toNat) = {1, 2, 5, 6, 10}) ∧
  (∀ (x : ℝ) (ν : ℤ), x = 10 → ν = -3 →
    (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Squarefree n ∧ 0 < (n : ℤ) + ν ∧
      Squarefree ((n : ℤ) + ν).toNat) = {5, 6, 10})

/-- Readings of `Two.PairBody` and `Two.SignMuBody` that the five pins above leave open. -/
def DefsPins : Prop :=
  (∀ (x : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), x = 10 → a1 = 1 → a2 = 1 → b1 = 0 → b2 = 1 →
    ∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt Two.lam ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt Two.lam ((a2 : ℤ) * (n : ℤ) + b2) =
      -4) ∧
  (∀ (x : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), x = 10 → a1 = 1 → a2 = 1 → b1 = 0 → b2 = -3 →
    ∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt Two.lam ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt Two.lam ((a2 : ℤ) * (n : ℤ) + b2) =
      1) ∧
  (∀ (x : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), x = 10 → a1 = 2 → a2 = 1 → b1 = -1 → b2 = 0 →
    ∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt Two.lam ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt Two.lam ((a2 : ℤ) * (n : ℤ) + b2) =
      -2) ∧
  (∀ (x : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), x = 10 → a1 = 1 → a2 = 1 → b1 = 0 → b2 = 1 →
    ∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt Two.mu ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt Two.mu ((a2 : ℤ) * (n : ℤ) + b2) =
      -3) ∧
  (∀ (x : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), x = 10 → a1 = 1 → a2 = 1 → b1 = 0 → b2 = -3 →
    ∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt Two.mu ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt Two.mu ((a2 : ℤ) * (n : ℤ) + b2) =
      -1) ∧
  (∀ (x : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), x = 10 → a1 = 2 → a2 = 1 → b1 = -1 → b2 = 0 →
    ∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt Two.mu ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt Two.mu ((a2 : ℤ) * (n : ℤ) + b2) =
      2) ∧
  (∀ (x : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), x = 10 → a1 = 1 → a2 = 2 → b1 = 0 → b2 = 0 →
    ¬ ((a1 : ℤ) * b2 ≠ (a2 : ℤ) * b1) ∧
    ∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt Two.lam ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt Two.lam ((a2 : ℤ) * (n : ℤ) + b2) =
      -10) ∧
  (∀ (x : ℝ) (ν e1 e2 : ℤ), x = 10 → ν = 1 → e1 = 1 → e2 = -1 →
    (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ArithmeticFunction.moebius n = e1 ∧ 0 < (n : ℤ) + ν ∧
      ArithmeticFunction.moebius ((n : ℤ) + ν).toNat = e2) = {1, 6, 10}) ∧
  (∀ (x : ℝ) (ν e1 e2 : ℤ), x = 10 → ν = -3 → e1 = 1 → e2 = -1 →
    (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ArithmeticFunction.moebius n = e1 ∧ 0 < (n : ℤ) + ν ∧
      ArithmeticFunction.moebius ((n : ℤ) + ν).toNat = e2) = {6, 10})

end TwoPins
