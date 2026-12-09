import CramerDefs

/-!
# Frozen definitions for Parity (the paper: Corollary cor:parity, first sentence, lines 155-156;
Corollary cor:additive, first assertion, lines 161-165; the announcement of [LWW] quoted at line 64)

Imports by name the frozen `CramerDefs` (`Cramer.CramerBody`, Theorem thm:cramer; through it `Cof2.Lw`, the model
`Λ_w`, and `Mob.MobBody`, `Mob.MultD`, `Mob.atInt`). Only definitions; no proofs. `L = log x`. Terms at nonpositive
integers are omitted (line 64): `Mob.atInt`.

* `mu`, `lam` : the Möbius and Liouville functions with complex values.

* `ParBody h` : `∑_{p ≤ x} h(p + ν) ≪ x L^{-3/2+η}` for every fixed `η > 0`, `ν ≠ 0`.
* `ParPiBody h` : the same as printed, `≪ π(x) L^{-1/2+η}` (line 156).
* `LittleO h` : `∑_{p ≤ x} h(p + ν) = o(π(x))` for every `ν ≠ 0` (for `h = μ`, `ν = 2`: the statement announced in
 [LWW], line 64).
* `Additive u` : `u(mn) = u(m) + u(n)` for coprime `m, n`, `u : ℕ → ℤ^d`.
* `CramerAt B0` : the text of `Cramer.CramerBody` after `∃ B0`, so that `Cramer.CramerBody ↔ ∃ B0, CramerAt B0`
 holds by definition (a pin of the stage).
* `AddAt B0` : the first assertion of cor:additive for `w` in the range of Theorem thm:cramer with the SAME `B_0`
 ("let `w`, `η` be as in Theorem thm:cramer"), uniformly in `d`, `u`, `k` and `w` (the paper has `d ≥ 1` and
 `O_{η,d,ν}`; here `d ≥ 0` and the constant does not depend on `d`).
* Targets: `MainMu`, `MainLam` (from Theorems thm:cramer and thm:mobius), `MainPi`, `MainLWW`,
 `MainAdd := ∀ B0, CramerAt B0 → AddAt B0`.

NOT here: the second sentence of cor:parity (shifted primes with `P^-(p+ν) > Z_0`) and the second part of
cor:additive (`Ω(p+2) = k`), which need further inputs of the literature.
-/

namespace Par

open Finset

/-- The Möbius function. -/
noncomputable def mu (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

/-- The Liouville function. -/
noncomputable def lam (n : ℕ) : ℂ := ((ArithmeticFunction.liouville n : ℤ) : ℂ)

/-- `∑_{p ≤ x} h(p + ν) ≪ x L^{-3/2+η}`. -/
def ParBody (h : ℕ → ℂ) : Prop :=
  ∀ (η : ℝ) (ν : ℤ), 0 < η → ν ≠ 0 → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Mob.atInt h ((p : ℤ) + ν)‖ ≤
      C * x * Real.log x ^ (-(3 / 2 : ℝ) + η)

/-- As printed (line 156): `∑_{p ≤ x} h(p + ν) ≪ π(x) L^{-1/2+η}`. -/
def ParPiBody (h : ℕ → ℂ) : Prop :=
  ∀ (η : ℝ) (ν : ℤ), 0 < η → ν ≠ 0 → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Mob.atInt h ((p : ℤ) + ν)‖ ≤
      C * (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x ^ (-(1 / 2 : ℝ) + η)

/-- `∑_{p ≤ x} h(p + ν) = o(π(x))`. -/
def LittleO (h : ℕ → ℂ) : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Mob.atInt h ((p : ℤ) + ν)‖ ≤ ε * (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- Additive with values in `ℤ^d`. -/
def Additive {d : ℕ} (u : ℕ → Fin d → ℤ) : Prop :=
  ∀ m n : ℕ, Nat.Coprime m n → u (m * n) = u m + u n

/-- The text of `Cramer.CramerBody` after `∃ B0`. -/
def CramerAt (B0 : ℝ) : Prop :=
  ∀ (η : ℝ) (fa : ℕ) (ν : ℤ), 0 < η → η < 1 / 2 → 1 ≤ fa → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (f : ℕ → ℂ) (w : ℝ), Mob.MultD f →
      Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (p : ℤ) + ν) -
          ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)

/-- The first assertion of cor:additive (lines 161-165), for `w` in the range with threshold `B0`. -/
def AddAt (B0 : ℝ) : Prop :=
  ∀ (η : ℝ) (ν : ℤ), 0 < η → η < 1 / 2 → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (d : ℕ) (u : ℕ → Fin d → ℤ) (k : Fin d → ℤ) (w : ℝ), Additive u →
      Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      |∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ 0 < (p : ℤ) + ν ∧ u ((p : ℤ) + ν).toNat = k),
            Real.log (p : ℝ) -
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν ∧ u ((n : ℤ) + ν).toNat = k),
            Cof2.Lw w n| ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)

/-- cor:parity, first sentence, for `μ`. -/
def MainMu : Prop := Cramer.CramerBody → Mob.MobBody → ParBody mu

/-- cor:parity, first sentence, for `λ`. -/
def MainLam : Prop := Cramer.CramerBody → Mob.MobBody → ParBody lam

/-- The printed form, from the other one (Chebyshev's lower bound for `π`). -/
def MainPi : Prop := ∀ h : ℕ → ℂ, ParBody h → ParPiBody h

/-- `o(π(x))`. -/
def MainLWW : Prop := ∀ h : ℕ → ℂ, ParPiBody h → LittleO h

/-- cor:additive, first assertion, with the `B_0` of Theorem thm:cramer. -/
def MainAdd : Prop := ∀ B0 : ℝ, CramerAt B0 → AddAt B0

end Par
