import ParDefs

/-!
# Frozen pins for Parity (goal, order of work, step 2)

Imports by name only the frozen `ParDefs` (sha256 a837848f15a3e2a4...; through it `CramerDefs` and the 33 files of
the parity chain). Statements only, as closed `Prop`s: no proof and no new definition. One node per pin.

1. `CramerPin` : `Cramer.CramerBody ↔ ∃ B0, Par.CramerAt B0`.
2. `AtIntPin` : for every `h : ℕ → ℂ` and every integer `m`: `Mob.atInt h m = 0` if `m ≤ 0`, and
 `Mob.atInt h m = h m.toNat` if `1 ≤ m`.
3. `MuLamPin` : `Par.mu` and `Par.lam` are `Mob.MultD`, and both equal `-1` at every prime.
4. `RZPin` : for every real `w`, the complex cast `n ↦ (ArcsMS.RZ w n : ℂ)` is `Mob.MultD`.
5. `LwPin` : for every real `w` and EVERY natural `n` (n = 0 included): `Cof2.Lw w n = Rough.cZ w` if every
 `p ∈ n.primeFactors` has `w < p`, and `Cof2.Lw w n = 0` otherwise. At `n = 0` it is true as stated:
 `Nat.primeFactors 0 = ∅`, so the condition holds vacuously and the value is `Rough.cZ w`, which is what the
 Lean text of `Cof2.Lw` gives there. (No sum of this stage uses `n = 0`.)
6. `CZPin` : `1 ≤ Rough.cZ w` for every real `w`.
7. `PiPin` : for every real `x`, the number of primes in `Icc 1 ⌊x⌋₊` is `Nat.primeCounting ⌊x⌋₊`.
8. `AddOnePin` : for every `d` and `u : ℕ → Fin d → ℤ`, `Par.Additive u → u 1 = 0`.
9. `MuSumPin` : the sum of `Par.mu (p + 2)` over the primes `p ≤ 30` is `-3`; and the same sum written as the sum
 of `ParBody` at `x = 30`, `ν = 2`, `h = Par.mu` (`Mob.atInt`, `Icc 1 ⌊x⌋₊`) is `-3`. To be proved by computation.
-/

namespace ParPins

open Finset

/-- Pin 1: `CramerAt` is the text of `Cramer.CramerBody` after its first quantifier. -/
def CramerPin : Prop := Cramer.CramerBody ↔ ∃ B0 : ℝ, Par.CramerAt B0

/-- Pin 2: the value of `Mob.atInt` at nonpositive and at positive integers. -/
def AtIntPin : Prop :=
  ∀ (h : ℕ → ℂ) (m : ℤ), (m ≤ 0 → Mob.atInt h m = 0) ∧ (1 ≤ m → Mob.atInt h m = h m.toNat)

/-- Pin 3: `μ` and `λ` are multiplicative with values in the unit disc, and `-1` at every prime. -/
def MuLamPin : Prop :=
  Mob.MultD Par.mu ∧ Mob.MultD Par.lam ∧ ∀ p : ℕ, p.Prime → Par.mu p = -1 ∧ Par.lam p = -1

/-- Pin 4: the complex cast of `ArcsMS.RZ w` is multiplicative with values in the unit disc, for every real `w`. -/
def RZPin : Prop := ∀ w : ℝ, Mob.MultD (fun n : ℕ => ((ArcsMS.RZ w n : ℝ) : ℂ))

/-- Pin 5: the model `Λ_w` at every natural `n`, `n = 0` included. -/
def LwPin : Prop :=
  ∀ (w : ℝ) (n : ℕ),
    ((∀ p ∈ n.primeFactors, w < (p : ℝ)) → Cof2.Lw w n = Rough.cZ w) ∧
    (¬ (∀ p ∈ n.primeFactors, w < (p : ℝ)) → Cof2.Lw w n = 0)

/-- Pin 6: `cZ w = ∏_{p ≤ w} p/(p-1)` is at least `1` for every real `w`. -/
def CZPin : Prop := ∀ w : ℝ, 1 ≤ Rough.cZ w

/-- Pin 7: the number of primes in `Icc 1 ⌊x⌋₊` is `π(⌊x⌋₊)`, for every real `x`. -/
def PiPin : Prop :=
  ∀ x : ℝ, ((Icc 1 ⌊x⌋₊).filter Nat.Prime).card = Nat.primeCounting ⌊x⌋₊

/-- Pin 8: an additive `u` vanishes at `1`. -/
def AddOnePin : Prop := ∀ (d : ℕ) (u : ℕ → Fin d → ℤ), Par.Additive u → u 1 = 0

/-- Pin 9: `∑_{p ≤ 30} μ(p + 2) = -3` (the values are `0, -1, -1, 0, -1, 1, -1, 1, 0, -1`), directly and as the
sum of `ParBody` at `x = 30`, `ν = 2`. -/
def MuSumPin : Prop :=
  (∑ p ∈ (Icc 1 30).filter Nat.Prime, Par.mu (p + 2)) = -3 ∧
    (∑ p ∈ (Icc 1 ⌊(30 : ℝ)⌋₊).filter Nat.Prime, Mob.atInt Par.mu ((p : ℤ) + 2)) = -3

end ParPins
