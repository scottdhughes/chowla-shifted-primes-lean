/-
Copyright (c) 2026 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk
-/
/-
Statement file of Mobius for A. Mellendijk's Selberg sieve
(github.com/amellendijk/selberg-sieve4, as carried by LeanPool/SelbergSieve4 at commit
63b7965ac44c0d561adc65d23dab7b3c29a0c4f3; Apache-2.0). No proofs here.
It restates, in the fresh namespace `SelbergPack`, with the same bodies, the definitions of
SS4SieveLemmas.lean (structure `Sieve`, `multSum`, `rem`, `siftedSum`, `selbergTerms`),
SS4Selberg.lean (structure `SelbergSieve`, `selbergBoundingSum`) and
SS4ApplicationsPrimeCountingUpperBound.lean (`CompletelyMultiplicative`), and states four
theorems of that pack as closed Props. The fresh namespace and the selective Mathlib imports
avoid the clash between the pack's global `SelbergSieve` and Mathlib.NumberTheory.SelbergSieve.
-/
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.Divisors

open scoped BigOperators ArithmeticFunction.omega

noncomputable section

namespace SelbergPack

/-- Data for a finite weighted sieve problem (SS4SieveLemmas.lean, `Sieve`). -/
structure Sieve where mk ::
  /-- Finite support of integers being sifted. -/
  support : Finset ℕ
  /-- Product of the primes used by the sieve. -/
  prodPrimes : ℕ
  prodPrimes_squarefree : Squarefree prodPrimes
  /-- Nonnegative weights on the support. -/
  weights : ℕ → ℝ
  weights_nonneg : ∀ n : ℕ, 0 ≤ weights n
  /-- Main term for the weighted support. -/
  totalMass : ℝ
  /-- Local density arithmetic function. -/
  nu : ArithmeticFunction ℝ
  nu_mult : nu.IsMultiplicative
  nu_pos_of_prime : ∀ p : ℕ, p.Prime → p ∣ prodPrimes → 0 < nu p
  nu_lt_one_of_prime : ∀ p : ℕ, p.Prime → p ∣ prodPrimes → nu p < 1

namespace Sieve

/-- SS4SieveLemmas.lean `multSum`: the weighted count of support elements divisible by `d`. -/
def multSum (s : Sieve) (d : ℕ) : ℝ :=
  ∑ n ∈ s.support, if d ∣ n then s.weights n else 0

/-- SS4SieveLemmas.lean `rem`: the remainder `multSum d - nu d * totalMass`. -/
def rem (s : Sieve) (d : ℕ) : ℝ :=
  s.multSum d - s.nu d * s.totalMass

/-- SS4SieveLemmas.lean `siftedSum`: the weighted count of support elements coprime to `prodPrimes`. -/
def siftedSum (s : Sieve) : ℝ :=
  ∑ d ∈ s.support, if Nat.Coprime s.prodPrimes d then s.weights d else 0

/-- SS4SieveLemmas.lean `selbergTerms`: `g = nu · ∏_{p | ·} 1/(1 - nu p)`. -/
def selbergTerms (s : Sieve) : ArithmeticFunction ℝ :=
  s.nu.pmul (ArithmeticFunction.prodPrimeFactors fun p => 1 / (1 - s.nu p))

end Sieve

/-- SS4Selberg.lean `SelbergSieve`: a sieve with a level `1 ≤ level`. -/
structure SelbergSieve extends Sieve where mk ::
  level : ℝ
  one_le_level : 1 ≤ level

namespace SelbergSieve

/-- SS4Selberg.lean `selbergBoundingSum`: the sum of `selbergTerms l` over `l ∣ prodPrimes`
with `l ^ 2 ≤ level` (the square taken in ℕ, then cast to ℝ, as in the pack). -/
def selbergBoundingSum (s : SelbergSieve) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors, if ((l ^ 2 : ℕ) : ℝ) ≤ s.level then s.selbergTerms l else 0

end SelbergSieve

/-- SS4ApplicationsPrimeCountingUpperBound.lean `PrimeUpperBound.CompletelyMultiplicative`. -/
def CompletelyMultiplicative (f : ArithmeticFunction ℝ) : Prop :=
  f 1 = 1 ∧ ∀ a b, f (a * b) = f a * f b

/-- Values that pin the definitions down, for every sieve with the stated data: `siftedSum`
counts the support elements coprime to `prodPrimes`; `multSum` and `rem` at `d = 2`; and
`selbergBoundingSum` at `prodPrimes = 6`, `level = 4`, `nu 2 = 1/2`, where `l = 2` sits on the
boundary `l ^ 2 = level` and is counted (a strict inequality would give 1). -/
def DefsPins : Prop :=
  (∀ s : Sieve, s.support = Finset.Icc 1 6 → s.prodPrimes = 6 → (∀ n, s.weights n = 1) →
      s.siftedSum = 2) ∧
  (∀ s : Sieve, s.support = Finset.Icc 1 6 → (∀ n, s.weights n = 1) → s.totalMass = 6 →
      s.nu 2 = 1 / 2 → s.multSum 2 = 3 ∧ s.rem 2 = 0) ∧
  (∀ s : SelbergSieve, s.prodPrimes = 6 → s.level = 4 → s.nu 2 = 1 / 2 →
      s.selbergBoundingSum = 2)

/-- SS4MainResults.lean `fundamental_theorem_simple`. -/
def FundamentalTheoremSimple : Prop :=
  ∀ s : SelbergSieve,
    s.siftedSum ≤
      s.totalMass / s.selbergBoundingSum +
        ∑ d ∈ s.prodPrimes.divisors, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0

/-- SS4Selberg.lean `SelbergSieve.selbergBoundingSum_pos`. -/
def BoundingSumPos : Prop :=
  ∀ s : SelbergSieve, 0 < s.selbergBoundingSum

/-- SS4ApplicationsPrimeCountingUpperBound.lean `PrimeUpperBound.selbergBoundingSum_ge_sum_div`. -/
def BoundingSumGeSumDiv : Prop :=
  ∀ s : SelbergSieve,
    (∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → p ∣ s.prodPrimes) →
    CompletelyMultiplicative s.nu →
    (∀ n, 0 ≤ s.nu n) →
    (∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1) →
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor (Real.sqrt s.level)), s.nu m

/-- SS4ApplicationsPrimeCountingUpperBound.lean `PrimeUpperBound.rem_sum_le_of_const`. -/
def RemSumLeOfConst : Prop :=
  ∀ (s : SelbergSieve) (C : ℝ), (∀ d > 0, |s.rem d| ≤ C) →
    ∑ d ∈ s.prodPrimes.divisors,
        (if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0)
      ≤ C * s.level * (1 + Real.log s.level) ^ 3

end SelbergPack

end
