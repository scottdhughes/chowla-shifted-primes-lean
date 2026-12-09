import Mathlib
import ModuliDefs
import BVDefs

/-!
# Frozen definitions for Parity2 (the paper: Corollary cor:parity, SECOND sentence, lines 155-157)

"Moreover, for even `ν` and uniformly for `Z_0 ≥ 2` with `log Z_0 ≤ L^{1/2-2η}`, the primes `p ≤ x` with
`P^-(p+ν) > Z_0` and `μ(p+ν) ≠ 0` number `≍ π(x)/log Z_0`, and among them those with `μ(p+ν) = 1` and those with
`μ(p+ν) = -1` have the same frequency up to a factor `1 + O(L^{-η})`." Here `L = log x`, `ν ≠ 0` is a fixed integer
of either sign, `η > 0` is fixed.

Only definitions; no proofs. Imports the fixed modules `ModuliDefs` (with it `FundLemmaDefs`) and `BVDefs`.

* `Rough Z n` : every prime factor of `n` is `> Z` (`P^-(n) > Z`; true for `n = 1`).
* `muRough Z n` : `μ(n)` if `Rough Z n`, else `0` (real values).
* `atInt f m` : `f m` for an integer `m ≥ 1`, and `0` for `m ≤ 0` (terms at nonpositive integers are omitted).
* `cnt ε ν Z x` : the number of primes `p ≤ x` with `p + ν ≥ 1`, `Rough Z (p + ν)` and `μ(p + ν) = ε`.
* `cntSq ν Z x` : the same with `μ(p + ν) ≠ 0` (so `cntSq = cnt 1 + cnt (-1)`).
* `MuRoughIn` (hypothesis; a uniform form of the FIRST sentence of cor:parity, kernel-checked by the top-level audit from
 Theorems thm:mobius and thm:cramer of the chain): for every `η > 0`, `ν ≠ 0` there are `C`, `x0` with
 `|∑_{p ≤ x} μ(p+ν) 1[Rough Z (p+ν)]| ≤ C x L^{-3/2+η}` for every `x ≥ x0` and every real `Z ≤ exp(L^{1/2})`.
* `Body` : the sentence. For every `η > 0` and even `ν ≠ 0` there are `c > 0`, `C`, `x0` such that for every
 `x ≥ x0` and every real `Z ≥ 2` with `log Z ≤ L^{1/2-2η}`:
 `c π(x)/log Z ≤ cntSq ν Z x ≤ C π(x)/log Z`, `cnt 1 ≤ (1 + C L^{-η}) cnt (-1)` and `cnt (-1) ≤ (1 + C L^{-η}) cnt 1`.
 For `η > 1/4` the range of `Z` is empty once `L^{1/2-2η} < log 2`, so the sentence is then vacuous for large `x`
 (as printed: "for each fixed `η > 0`").
* Target: `Main := BV.BVIn → FundLemma.Lower → FundLemma.Upper → Moduli.DyadicIn → Moduli.BandEst → MuRoughIn → Body`.
* Pins: `RoughPin`, `CntPin`, `SumPin`.
-/

namespace Par2

open Finset

/-- `P^-(n) > Z`: every prime factor of `n` exceeds `Z`. -/
def Rough (Z : ℝ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, Z < (p : ℝ)

open Classical in
/-- `μ(n)` on the integers free of prime factors `≤ Z`, and `0` elsewhere. -/
noncomputable def muRough (Z : ℝ) (n : ℕ) : ℝ :=
  if Rough Z n then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0

/-- The value at an integer argument; `0` at nonpositive arguments. -/
def atInt (f : ℕ → ℝ) (m : ℤ) : ℝ := if 0 < m then f m.toNat else 0

open Classical in
/-- The number of primes `p ≤ x` with `p + ν ≥ 1`, `P^-(p + ν) > Z` and `μ(p + ν) = ε`. -/
noncomputable def cnt (ε : ℤ) (ν : ℤ) (Z x : ℝ) : ℕ :=
  ((Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ 0 < (p : ℤ) + ν ∧ Rough Z ((p : ℤ) + ν).toNat ∧
    ArithmeticFunction.moebius ((p : ℤ) + ν).toNat = ε).card

open Classical in
/-- The number of primes `p ≤ x` with `p + ν ≥ 1`, `P^-(p + ν) > Z` and `μ(p + ν) ≠ 0`. -/
noncomputable def cntSq (ν : ℤ) (Z x : ℝ) : ℕ :=
  ((Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ 0 < (p : ℤ) + ν ∧ Rough Z ((p : ℤ) + ν).toNat ∧
    ArithmeticFunction.moebius ((p : ℤ) + ν).toNat ≠ 0).card

/-- Hypothesis: `∑_{p ≤ x} μ(p + ν) 1[P^-(p + ν) > Z] ≪ x L^{-3/2+η}`, uniformly in `Z ≤ exp(L^{1/2})`. -/
def MuRoughIn : Prop :=
  ∀ (η : ℝ) (ν : ℤ), 0 < η → ν ≠ 0 → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ Z : ℝ,
    Z ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      |∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, atInt (muRough Z) ((p : ℤ) + ν)| ≤
        C * x * Real.log x ^ (-(3 / 2 : ℝ) + η)

/-- The second sentence of cor:parity. -/
def Body : Prop :=
  ∀ (η : ℝ) (ν : ℤ), 0 < η → ν ≠ 0 → Even ν → ∃ c C x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∀ Z : ℝ, 2 ≤ Z →
    Real.log Z ≤ Real.log x ^ ((1 / 2 : ℝ) - 2 * η) →
      c * (Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log Z ≤ (cntSq ν Z x : ℝ) ∧
      (cntSq ν Z x : ℝ) ≤ C * (Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log Z ∧
      (cnt 1 ν Z x : ℝ) ≤ (1 + C * Real.log x ^ (-η)) * (cnt (-1) ν Z x : ℝ) ∧
      (cnt (-1) ν Z x : ℝ) ≤ (1 + C * Real.log x ^ (-η)) * (cnt 1 ν Z x : ℝ)

/-- The target. -/
def Main : Prop :=
  BV.BVIn → FundLemma.Lower → FundLemma.Upper → Moduli.DyadicIn → Moduli.BandEst → MuRoughIn → Body

/-- Pin: `Rough`, `muRough` (strict cutoff `p > Z`, real `Z`, `n = 1`, negative `Z`) and `atInt` (the value `0` at
nonpositive arguments, also for a function that does not vanish at `0`). -/
def RoughPin : Prop :=
  Rough 2 15 ∧ ¬ Rough 3 15 ∧ Rough (5 / 2) 15 ∧ ¬ Rough 2 6 ∧ (∀ Z : ℝ, Rough Z 1) ∧ Rough (-1) 6 ∧
    muRough 2 15 = 1 ∧ muRough 3 15 = 0 ∧ muRough (5 / 2) 15 = 1 ∧ muRough 2 9 = 0 ∧ muRough 2 7 = -1 ∧
    muRough 7 1 = 1 ∧ muRough 2 6 = 0 ∧ muRough (-1) 6 = 1 ∧
    atInt (muRough 2) 7 = -1 ∧ atInt (muRough 2) 0 = 0 ∧ atInt (muRough 2) (-7) = 0 ∧ atInt (muRough 2) 1 = 1 ∧
    atInt (fun _ => 1) 0 = 0 ∧ atInt (fun _ => 1) (-3) = 0 ∧ atInt (fun n : ℕ => (n : ℝ)) 5 = 5

/-- Pin: the counts at `x = 14` (primes `2, 3, 5, 7, 11, 13`).
`ν = 2`: `p + 2 = 4, 5, 7, 9, 13, 15`; `Z = 2`: `μ = 1` at `15`, `μ = -1` at `5, 7, 13`, `9` is not squarefree, `4` is
not rough; `Z = 3`: `15` drops out (`3` is not `> 3`); `Z = 5/2`: as `Z = 2`. `x = 12`: without `13 + 2 = 15`.
`ν = -2`: `p - 2 = 0, 1, 3, 5, 9, 11`: `0` is omitted, `μ(1) = 1`. `ν = 6`: `8, 9, 11, 13, 17, 19`. `ν = -6`:
`7 - 6 = 1`, `11 - 6 = 5`, `13 - 6 = 7`. `x = 25/2` is `x = 12` (the prime `13` is not counted). -/
def CntPin : Prop :=
  cnt 1 2 2 14 = 1 ∧ cnt (-1) 2 2 14 = 3 ∧ cntSq 2 2 14 = 4 ∧
    cnt 1 2 3 14 = 0 ∧ cnt (-1) 2 3 14 = 3 ∧ cntSq 2 3 14 = 3 ∧
    cnt 1 2 (5 / 2) 14 = 1 ∧ cntSq 2 (5 / 2) 14 = 4 ∧
    cnt 1 2 2 12 = 0 ∧ cntSq 2 2 12 = 3 ∧
    cnt 1 (-2) 2 14 = 1 ∧ cnt (-1) (-2) 2 14 = 3 ∧ cntSq (-2) 2 14 = 4 ∧
    cnt 1 6 2 14 = 0 ∧ cnt (-1) 6 2 14 = 4 ∧ cntSq 6 2 14 = 4 ∧
    cnt 1 (-6) 2 14 = 1 ∧ cnt (-1) (-6) 2 14 = 2 ∧ cnt (-1) (-6) 2 (25 / 2) = 1 ∧ cntSq (-6) 2 (25 / 2) = 2

/-- Pin: the sum of `MuRoughIn` at `x = 14` is `cnt 1 - cnt (-1)`: `-2` for `ν = 2`, `Z = 2`; `-3` for `Z = 3`;
`-2` for `ν = -2`, `Z = 2`; and at `x = 25/2`, `ν = -6`, `Z = 2`: `μ(1) + μ(5) = 0`. -/
def SumPin : Prop :=
  (∑ p ∈ (Icc 1 ⌊(14 : ℝ)⌋₊).filter Nat.Prime, atInt (muRough 2) ((p : ℤ) + 2)) = -2 ∧
    (∑ p ∈ (Icc 1 ⌊(14 : ℝ)⌋₊).filter Nat.Prime, atInt (muRough 3) ((p : ℤ) + 2)) = -3 ∧
    (∑ p ∈ (Icc 1 ⌊(14 : ℝ)⌋₊).filter Nat.Prime, atInt (muRough 2) ((p : ℤ) + (-2))) = -2 ∧
    (∑ p ∈ (Icc 1 ⌊(25 / 2 : ℝ)⌋₊).filter Nat.Prime, atInt (muRough 2) ((p : ℤ) + (-6))) = 0

end Par2
