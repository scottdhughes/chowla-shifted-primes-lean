import TwoDefs

/-!
# TwoPlan: the decomposition of the four targets of Two

the paper (sha256 f178a5fbc47e5ee2...), Corollary cor:two (statement lines 145-151 of that file; the goal
cites 163-168) and its proof (lines 304-306). Imports the frozen `TwoDefs` by name (through it `MobDefs`,
`MsDefs` and the chain). Only closed propositions; no proofs. `L = log x`. All sums are over `1 ≤ n ≤ x`.

Named bodies (conclusions; not nodes): `LamSum`, `LamShiftBody`, `MuCharBody`, `MuAPBody`, `MuSqClassBody`,
`MuSqShiftBody`. Statements (one node each):

* `PairFromChow` : step 1. `Mob.ChowBody` gives `Two.PairBody h` for every `h` with `Mob.MultD h` and
 `h p = -1` at every prime (`η < 1`: Theorem thm:chowla at `f = g = h`; `η ≥ 1`: the trivial bound).
* `LamDiv` : `λ(n) = ∑_{d² ∣ n} μ(n / d²)` for `n ≥ 1` (the identity the paper quotes in step 2).
* `LamPNT` (required) : `MuPNT → LamSum`, `|∑_{n ≤ x} λ(n)| ≤ C x / log x` for `x ≥ 2`.
* `LamShift` : `LamSum → LamShiftBody`, the two linear sums of step 2 with `n + ν ≥ 1` as in `TwoDefs`.
* `SignLamExpand` : step 2, exact: `4 #{…} = #{n + ν ≥ 1} + ε₁ ∑ λ(n) + ε₂ ∑ λ(n + ν) + ε₁ε₂ ∑ λ(n) λ(n + ν)`.
* `SignLamOfSums` : `PairBody lam → LamShiftBody → SignLamBody` (the expansion and the bookkeeping).
* `MuChar` : `MuPNT → SWIK → MuCharBody`, `μ` twisted by EVERY character modulo `q ≥ 1`, bound `C q² x L^{-A}`.
* `MuCoprimeConv`, `SmoothRankin` (optional pieces of `MuChar`) : the exact identity
 `∑_{n ≤ N, (n,q)=1} ψ(n) μ(n) = ∑_{d ≤ N, d | q^∞} ψ(d) ∑_{m ≤ N/d} ψ(m) μ(m)` for completely multiplicative `ψ`,
 and Rankin's bound `∑_{Y < d ≤ N, d | q^∞} 1/d ≤ 2q/√Y`.
* `MuAPOfChar` : `MuCharBody → MuAPBody` (orthogonality of the characters modulo `q`).
* `MuAP` (required) : `MuPNT → SWIK → MuAPBody`, `|∑_{n ≤ x, n ≡ c (q)} μ(n)| ≤ C q³ x L^{-A}` for every `A > 0`,
 every `q ≥ 1`, every `c` coprime to `q`, every `x ≥ 2`, one `C` for each `A`.
* `MuSqClass` : `MuAPBody → MuSqClassBody`, the same for EVERY class modulo a square `d²` (step 3, `t = (c, d²)`).
* `MuSqDiv` : `μ²(m) = ∑_{d² ∣ m} μ(d)` for `m ≥ 1`.
* `MuSqShift` (required) : `MuAPBody → MuSqShiftBody`, the two sums of step 3 are `≪ x / log x`.
* `SignMuExpand` : step 3, exact: `4 #{…} = #{both squarefree} + ε₁ ∑ μ(n) μ²(n+ν) + ε₂ ∑ μ²(n) μ(n+ν)
 + ε₁ε₂ ∑ μ(n) μ(n+ν)`.
* `SignMuOfSums` : `PairBody mu → MuSqShiftBody → SignMuBody`.

The four targets then follow in one line each from these and the pins of `TwoPins` (`Mob.MultD` of `lam` and
`mu`, and their value `-1` at primes):
`Two.Lam`, `Two.Mu` from `PairFromChow`; `Two.SignLam` from `PairFromChow`, `LamPNT`, `LamShift`,
`SignLamOfSums`; `Two.SignMu` from `PairFromChow`, `MuAP`, `MuSqShift`, `SignMuOfSums`.
-/

namespace TwoPlan

open Finset

/-! ## Step 1 -/

/-- Step 1: Theorem thm:chowla at `f = g = h` for `η < 1`; for `η ≥ 1` the bound is trivial. -/
def PairFromChow : Prop :=
  Mob.ChowBody → ∀ h : ℕ → ℂ, Mob.MultD h → (∀ p : ℕ, p.Prime → h p = -1) → Two.PairBody h

/-! ## Step 2: the Liouville function -/

/-- `λ(n) = ∑_{d² ∣ n} μ(n / d²)` for `n ≥ 1`. -/
def LamDiv : Prop :=
  ∀ n : ℕ, 1 ≤ n → ArithmeticFunction.liouville n =
    ∑ d ∈ (Icc 1 n).filter (fun d : ℕ => d ^ 2 ∣ n), ArithmeticFunction.moebius (n / d ^ 2)

/-- The bound for the sum of `λ`: `|∑_{n ≤ x} λ(n)| ≤ C x / log x` for `x ≥ 2`. -/
def LamSum : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.liouville n : ℤ) : ℝ)| ≤ C * x / Real.log x

/-- LamPNT (required intermediate): the bound for the sum of `λ`, from `MuPNT`. -/
def LamPNT : Prop := ArcsMS.MuPNT → LamSum

/-- The two linear sums of step 2, over `1 ≤ n ≤ x` with `n + ν ≥ 1` (as in `Two.SignLamBody`), for every
integer `ν`: each is at most `C x / log x` for `x ≥ x0`. -/
def LamShiftBody : Prop :=
  ∀ ν : ℤ, ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ((ArithmeticFunction.liouville n : ℤ) : ℝ)| ≤ C * x / Real.log x ∧
    |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ((ArithmeticFunction.liouville ((n : ℤ) + ν).toNat : ℤ) : ℝ)| ≤ C * x / Real.log x

/-- The shift of step 2: from the bound for the sum of `λ` to the two linear sums. -/
def LamShift : Prop := LamSum → LamShiftBody

/-- Step 2, exact: `1_{λ(n) = ε} = (1 + ε λ(n)) / 2` for `n ≥ 1`, expanded over `1 ≤ n ≤ N`, `n + ν ≥ 1`. -/
def SignLamExpand : Prop :=
  ∀ (ν e1 e2 : ℤ) (N : ℕ), (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) →
    4 * (((Icc 1 N).filter (fun n : ℕ => ArithmeticFunction.liouville n = e1 ∧ 0 < (n : ℤ) + ν ∧
            ArithmeticFunction.liouville ((n : ℤ) + ν).toNat = e2)).card : ℤ) =
      (((Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).card : ℤ) +
      e1 * ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν), ArithmeticFunction.liouville n +
      e2 * ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ArithmeticFunction.liouville ((n : ℤ) + ν).toNat +
      e1 * e2 * ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ArithmeticFunction.liouville n * ArithmeticFunction.liouville ((n : ℤ) + ν).toNat

/-- The sign patterns of `λ` from the cross term (`PairBody lam`) and the two linear sums. -/
def SignLamOfSums : Prop := Two.PairBody Two.lam → LamShiftBody → Two.SignLamBody

/-! ## Step 4: `μ` in arithmetic progressions -/

/-- `μ` twisted by every Dirichlet character `χ` modulo every `q ≥ 1` (primitive or not):
`‖∑_{n ≤ x} χ(n) μ(n)‖ ≤ C q² x L^{-A}` for `x ≥ 2`, one `C` for each `A > 0`. -/
def MuCharBody : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → ∀ x : ℝ, 2 ≤ x →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
      C * (q : ℝ) ^ 2 * x * Real.log x ^ (-A)

/-- Step 4, first half: reduce each character to the primitive one inducing it (`SWIK` for conductor `> 2`,
`MuPNT` for conductor `1`; conductor `2` does not occur), with `μ 1_{(·, q) = 1}` written as the convolution
of `μ` with the indicator of the integers all of whose prime factors divide `q`. -/
def MuChar : Prop := ArcsMS.MuPNT → ArcsMS.SWIK → MuCharBody

/-- Optional piece of `MuChar`: `μ 1_{(·, q) = 1}` is the convolution of `μ` with the indicator of the integers
all of whose prime factors divide `q`, twisted by a completely multiplicative `ψ`: for `q ≥ 1` and every `N`,
`∑_{n ≤ N, (n, q) = 1} ψ(n) μ(n) = ∑_{d ≤ N, every prime factor of d divides q} ψ(d) ∑_{m ≤ N/d} ψ(m) μ(m)`. -/
def MuCoprimeConv : Prop :=
  ∀ (q : ℕ) (ψ : ℕ → ℂ), 1 ≤ q → ψ 1 = 1 → (∀ m n : ℕ, ψ (m * n) = ψ m * ψ n) → ∀ N : ℕ,
    ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q), ψ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ) =
      ∑ d ∈ (Icc 1 N).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, p ∣ q),
        ψ d * ∑ m ∈ Icc 1 (N / d), ψ m * ((ArithmeticFunction.moebius m : ℤ) : ℂ)

/-- Optional piece of `MuChar`: Rankin's bound for the integers all of whose prime factors divide `q`
(`∑_d d^{-1/2} = ∏_{p ∣ q} (1 - p^{-1/2})^{-1} ≤ 2q`): for `q, Y ≥ 1` and every `N`,
`∑_{Y < d ≤ N, every prime factor of d divides q} 1/d ≤ 2q / √Y`. -/
def SmoothRankin : Prop :=
  ∀ q Y N : ℕ, 1 ≤ q → 1 ≤ Y →
    ∑ d ∈ (Icc 1 N).filter (fun d : ℕ => (∀ p ∈ d.primeFactors, p ∣ q) ∧ Y < d), (1 / (d : ℝ)) ≤
      2 * (q : ℝ) / Real.sqrt (Y : ℝ)

/-- `μ` in a reduced class: `|∑_{n ≤ x, n ≡ c (q)} μ(n)| ≤ C q³ x L^{-A}` for every `q ≥ 1`, every `c` coprime
to `q` and every `x ≥ 2`, one `C` for each `A > 0`. -/
def MuAPBody : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ q c : ℕ, 1 ≤ q → Nat.Coprime c q → ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n ≡ c [MOD q]), ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
      C * (q : ℝ) ^ 3 * x * Real.log x ^ (-A)

/-- Step 4, second half: the orthogonality of the characters modulo `q`. -/
def MuAPOfChar : Prop := MuCharBody → MuAPBody

/-- MuAP (required intermediate): "the Siegel-Walfisz theorem for `μ`" (step 4), from `MuPNT` and `SWIK`. -/
def MuAP : Prop := ArcsMS.MuPNT → ArcsMS.SWIK → MuAPBody

/-! ## Step 3: the Möbius function -/

/-- `μ` in EVERY class modulo a square `d²`, reduced or not: `|∑_{n ≤ x, n ≡ c (d²)} μ(n)| ≤ C d⁶ x L^{-A}` for
every `d ≥ 1`, every `c` and every `x ≥ 2`, one `C` for each `A > 0`. -/
def MuSqClassBody : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ d c : ℕ, 1 ≤ d → ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n ≡ c [MOD d ^ 2]),
        ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
      C * (d : ℝ) ^ 6 * x * Real.log x ^ (-A)

/-- Step 3, the classes that are not reduced: with `t = (c, d²)`, every term vanishes unless `t` is squarefree,
and then `n = t n'` with `n'` in a reduced class modulo `d² / t` and `μ(n) = μ(t) μ(n')`. -/
def MuSqClass : Prop := MuAPBody → MuSqClassBody

/-- `μ²(m) = ∑_{d² ∣ m} μ(d)` for `m ≥ 1`. -/
def MuSqDiv : Prop :=
  ∀ m : ℕ, 1 ≤ m → ArithmeticFunction.moebius m ^ 2 =
    ∑ d ∈ (Icc 1 m).filter (fun d : ℕ => d ^ 2 ∣ m), ArithmeticFunction.moebius d

/-- The two sums of step 3, `∑ μ(n) μ²(n + ν)` and `∑ μ²(n) μ(n + ν)` over `1 ≤ n ≤ x` with `n + ν ≥ 1` (as in
`Two.SignMuBody`), for every integer `ν`: each is at most `C x / log x` for `x ≥ x0`. -/
def MuSqShiftBody : Prop :=
  ∀ ν : ℤ, ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius ((n : ℤ) + ν).toNat : ℤ) : ℝ) ^ 2| ≤ C * x / Real.log x ∧
    |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 *
          ((ArithmeticFunction.moebius ((n : ℤ) + ν).toNat : ℤ) : ℝ)| ≤ C * x / Real.log x

/-- MuSqShift (required intermediate): the two sums of step 3, from `μ` in reduced classes (`MuAPBody`).
`μ²(m) = ∑_{d² ∣ m} μ(d)`; the `d > L` are trivial; for `d ≤ L` the classes modulo `d²`. -/
def MuSqShift : Prop := MuAPBody → MuSqShiftBody

/-- Step 3, exact: `1_{μ(n) = ε} = (μ²(n) + ε μ(n)) / 2`, expanded over `1 ≤ n ≤ N`, `n + ν ≥ 1`. -/
def SignMuExpand : Prop :=
  ∀ (ν e1 e2 : ℤ) (N : ℕ), (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) →
    4 * (((Icc 1 N).filter (fun n : ℕ => ArithmeticFunction.moebius n = e1 ∧ 0 < (n : ℤ) + ν ∧
            ArithmeticFunction.moebius ((n : ℤ) + ν).toNat = e2)).card : ℤ) =
      (((Icc 1 N).filter (fun n : ℕ => Squarefree n ∧ 0 < (n : ℤ) + ν ∧
          Squarefree ((n : ℤ) + ν).toNat)).card : ℤ) +
      e1 * ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ArithmeticFunction.moebius n * ArithmeticFunction.moebius ((n : ℤ) + ν).toNat ^ 2 +
      e2 * ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ArithmeticFunction.moebius n ^ 2 * ArithmeticFunction.moebius ((n : ℤ) + ν).toNat +
      e1 * e2 * ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ArithmeticFunction.moebius n * ArithmeticFunction.moebius ((n : ℤ) + ν).toNat

/-- The sign patterns of `μ` from the cross term (`PairBody mu`) and the two sums of step 3. -/
def SignMuOfSums : Prop := Two.PairBody Two.mu → MuSqShiftBody → Two.SignMuBody

end TwoPlan
