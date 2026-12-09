import CofDefs
import VsumDefs

/-!
# Frozen definitions for Mobius (the paper, Theorems thm:mobius and thm:chowla: lines 60-81, 245-292)

Imports by name the frozen `CofDefs` (the first bound of (eq:cofactorg), `Cof.CofBody`) and `VsumDefs`
(the band sum `Band.Vsum` of Mertens). Only definitions; no proofs. `L = log x`.

* `MultD f` : `f : ℕ → 𝔻` is multiplicative in the usual sense: `f 1 = 1`, `f (m n) = f m · f n` for coprime
 `m, n`, and `|f| ≤ 1`. The functions may depend on `x` (line 64): they are quantified after `x`.
* `atInt f m` : the value of `f` at the integer `m`, and `0` when `m ≤ 0` (line 64: "Terms in which a function is
 evaluated at a nonpositive integer are omitted from all sums").
* `VThree` : the audited band estimate V3 of Mertens, `V = log c + o(1)`: for `c > 1` and `ε > 0`,
 `|Vsum c w − log c| ≤ ε` for `w ≥ W_0`.
* `MobBody` : Theorem thm:mobius (lines 66-72). For fixed `0 < η < 1/2` and integers `a_1, a_2 ≥ 1`, `b_1, b_2`
 with `a_1 b_2 ≠ a_2 b_1` there are `C`, `x_0` (depending only on `η` and the forms) such that for `x ≥ x_0` and
 all multiplicative `f, g : ℕ → 𝔻` with `g(p) = −1` for all primes `p > exp(L^{1−η})`,
 `|∑_{n ≤ x} g(a_1 n + b_1) f(a_2 n + b_2)| ≤ C x L^{−1/2+η}`.
* `ChowBody` : Theorem thm:chowla (lines 76-81): for `0 < η < 1`, if `f(p) = g(p) = −1` for all primes
 `p > exp(L^{1−η})`, the bound is `C x L^{−1+η}`.
* `Main := Cof.CofBody → VThree → MobBody` and `MainChowla := Cof.CofBody → VThree → ChowBody` : the targets.
-/

namespace Mob

open Finset

/-- Multiplicative with values in the unit disc. -/
def MultD (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) ∧ ∀ n : ℕ, ‖f n‖ ≤ 1

/-- The value at an integer; `0` at nonpositive integers (line 64). -/
def atInt (f : ℕ → ℂ) (m : ℤ) : ℂ := if 0 < m then f m.toNat else 0

/-- V3 of Mertens: `V = log c + o(1)`. -/
def VThree : Prop :=
  ∀ c : ℝ, 1 < c → ∀ eps : ℝ, 0 < eps → ∃ W0 : ℝ, ∀ w : ℝ, W0 ≤ w → |Band.Vsum c w - Real.log c| ≤ eps

/-- Theorem thm:mobius (lines 66-72). -/
def MobBody : Prop :=
  ∀ (η : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), 0 < η → η < 1 / 2 → 1 ≤ a1 → 1 ≤ a2 →
    (a1 : ℤ) * b2 ≠ (a2 : ℤ) * b1 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ f g : ℕ → ℂ, MultD f → MultD g →
      (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - η)) < (p : ℝ) → g p = -1) →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, atInt g ((a1 : ℤ) * (n : ℤ) + b1) * atInt f ((a2 : ℤ) * (n : ℤ) + b2)‖ ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)

/-- Theorem thm:chowla (lines 76-81). -/
def ChowBody : Prop :=
  ∀ (η : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), 0 < η → η < 1 → 1 ≤ a1 → 1 ≤ a2 →
    (a1 : ℤ) * b2 ≠ (a2 : ℤ) * b1 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ f g : ℕ → ℂ, MultD f → MultD g →
      (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - η)) < (p : ℝ) → f p = -1 ∧ g p = -1) →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, atInt g ((a1 : ℤ) * (n : ℤ) + b1) * atInt f ((a2 : ℤ) * (n : ℤ) + b2)‖ ≤
        C * x * Real.log x ^ (-(1 : ℝ) + η)

/-- Theorem thm:mobius from the first bound of (eq:cofactorg) and the band estimate. -/
def Main : Prop := Cof.CofBody → VThree → MobBody

/-- Theorem thm:chowla from the same. -/
def MainChowla : Prop := Cof.CofBody → VThree → ChowBody

end Mob
