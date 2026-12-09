import MobDefs

/-!
# Frozen definitions for Two (the paper, Corollary cor:two: lines 163-168, proof lines 304-306)

Imports by name the frozen `MobDefs` (Theorem thm:chowla, `Mob.ChowBody`; the value at an integer `Mob.atInt`),
and through it `MsDefs` (`ArcsMS.MuPNT`, `ArcsMS.SWIK`). Only definitions; no proofs. `L = log x`.

* `lam`, `mu` : the Liouville and Möbius functions (Mathlib's), as complex-valued functions on `ℕ`.
* `PairBody h` : for every `η > 0` and forms `a_1 n + b_1`, `a_2 n + b_2` (`a_1, a_2 ≥ 1`, `a_1 b_2 ≠ a_2 b_1`)
 there are `C`, `x_0` with `|∑_{n ≤ x} h(a_1 n + b_1) h(a_2 n + b_2)| ≤ C x L^{−1+η}` for `x ≥ x_0`; terms with a
 nonpositive argument are omitted (line 64). The corollary's first sentence is `PairBody lam` and `PairBody mu`.
* `SignLamBody` : for `η > 0`, `ν ≠ 0`, `ε_1, ε_2 ∈ {±1}`:
 `|#{n ≤ x : λ(n) = ε_1, n + ν ≥ 1, λ(n+ν) = ε_2} − x/4| ≤ C x L^{−1+η}`.
* `SignMuBody` : the same for `μ`, with `x/4` replaced by `(1/4) #{n ≤ x : n + ν ≥ 1, n and n + ν squarefree}`.
* Targets: `Lam := Mob.ChowBody → PairBody lam`, `Mu := Mob.ChowBody → PairBody mu`,
 `SignLam := Mob.ChowBody → ArcsMS.MuPNT → SignLamBody`,
 `SignMu := Mob.ChowBody → ArcsMS.MuPNT → ArcsMS.SWIK → SignMuBody`.
-/

namespace Two

open Finset

/-- The Liouville function. -/
noncomputable def lam (n : ℕ) : ℂ := ((ArithmeticFunction.liouville n : ℤ) : ℂ)

/-- The Möbius function. -/
noncomputable def mu (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

/-- The first sentence of cor:two for the function `h`. -/
def PairBody (h : ℕ → ℂ) : Prop :=
  ∀ (η : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), 0 < η → 1 ≤ a1 → 1 ≤ a2 → (a1 : ℤ) * b2 ≠ (a2 : ℤ) * b1 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt h ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt h ((a2 : ℤ) * (n : ℤ) + b2)‖ ≤
        C * x * Real.log x ^ (-(1 : ℝ) + η)

/-- The sign patterns of `λ` (second sentence of cor:two). -/
def SignLamBody : Prop :=
  ∀ (η : ℝ) (ν e1 e2 : ℤ), 0 < η → ν ≠ 0 → (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      |(((Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ArithmeticFunction.liouville n = e1 ∧ 0 < (n : ℤ) + ν ∧
            ArithmeticFunction.liouville ((n : ℤ) + ν).toNat = e2)).card : ℝ) - x / 4| ≤
        C * x * Real.log x ^ (-(1 : ℝ) + η)

/-- The sign patterns of `μ` (second sentence of cor:two). -/
def SignMuBody : Prop :=
  ∀ (η : ℝ) (ν e1 e2 : ℤ), 0 < η → ν ≠ 0 → (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      |(((Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ArithmeticFunction.moebius n = e1 ∧ 0 < (n : ℤ) + ν ∧
            ArithmeticFunction.moebius ((n : ℤ) + ν).toNat = e2)).card : ℝ) -
          (1 / 4 : ℝ) * (((Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Squarefree n ∧ 0 < (n : ℤ) + ν ∧
            Squarefree ((n : ℤ) + ν).toNat)).card : ℝ)| ≤
        C * x * Real.log x ^ (-(1 : ℝ) + η)

def Lam : Prop := Mob.ChowBody → PairBody lam

def Mu : Prop := Mob.ChowBody → PairBody mu

def SignLam : Prop := Mob.ChowBody → ArcsMS.MuPNT → SignLamBody

def SignMu : Prop := Mob.ChowBody → ArcsMS.MuPNT → ArcsMS.SWIK → SignMuBody

end Two
