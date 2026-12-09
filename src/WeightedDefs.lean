import TruncDefs
import CramerDefs

/-!
# Frozen definitions for Weighted (the paper: Theorem thm:weighted, lines 123-132, proof lines
340-346; Theorem thm:divisor, lines 102-104, proof lines 348-350; the remark of line 134)

Imports by name the frozen `TruncDefs` (`Trunc.MultNN`, `Trunc.Body1`, `Trunc.Body2`, `Trunc.BrunBody`,
`Trunc.DCClass`, `Trunc.DCMoment`; through `Cof2Defs` the model `Cof2.Lw`) and `CramerDefs` (`Cramer.CramerBody`;
through it `MobDefs`: `Mob.MultD`, `Mob.atInt`, `Mob.VThree`, `Mob.MobBody`). Only definitions; no proofs.
`L = log x`; `d_C` is `TypeI.tau C`.

* `MultC f` : `f : ℕ → ℂ` multiplicative in the usual sense (line 64), not necessarily bounded.
* `Density F δ E0 x` : (eq:density), line 126: for `2 ≤ y < y' ≤ x`, the sum of `F(q)/q` over primes
 `y < q ≤ y'` is at least `δ log(log y'/log y) − E0`.
* `WMobBody`, `WCramBody` : Theorem thm:weighted (lines 123-132): for a fixed integer `C ≥ 1` and `E0 ≥ 0`, for
 every nonnegative multiplicative `F ≤ d_C` and `0 ≤ δ ≤ C` with (eq:density), Theorems thm:mobius and thm:cramer
 hold for every multiplicative `f` with `|f| ≤ F`, with `B_0` depending on `C`, constants depending also on `C`
 and `E0`, and `x L^{−1/2+η}` replaced by `x L^{−1−δ/2+η} exp(∑_{q≤x} F(q)/q)`. `F, δ, f, g` may depend on `x`
 (line 64; (eq:density) involves `x`): they come after `x`. The bounds `F ≤ d_C` and `|f| ≤ F` are asked on the
 positive integers only (values at `0` are never used: `Mob.atInt`). ORDER in `WCramBody`: `C`, then `B_0`,
 then `E0, η, 𝔞, ν`, then the constant and the threshold.
* `DivMobBody`, `DivCramBody` : Theorem thm:divisor (lines 102-104): for a fixed integer `C ≥ 1`, Theorems
 thm:mobius and thm:cramer hold for every multiplicative `f` with `|f| ≤ d_C`, with `B_0` depending on `C`, and
 the exponent `−1/2 + η` of `L` replaced by `C(1/2 + η) − 1`.
* Pins: `WGenMob`, `WGenCram` (line 134: `F = 1`, `δ = 1` gives back Theorems thm:mobius and thm:cramer);
 `DivGenMob`, `DivGenCram` (`C = 1` gives them back).
* Targets, one per form. `MainWMob := Trunc.Body1 → Trunc.BrunBody → Trunc.DCClass → Trunc.DCMoment → Mob.VThree →
 WMobBody` and `MainWCram := Trunc.Body2 → Trunc.BrunBody → Trunc.DCClass → Trunc.DCMoment → Mob.VThree →
 WCramBody` (Theorem thm:weighted from Lemma lem:trunc, Lemma lem:brun, line 341, the second moment of `d_C` and
 the band estimate; the shapes of `Mob.Main` and `Cramer.Main` with the lemmas for unbounded functions added).
 `MainDMob := WMobBody → DivMobBody` and `MainDCram := WCramBody → DivCramBody` (Theorem thm:divisor from Theorem
 thm:weighted, line 349).
-/

namespace Weighted

open Finset

/-- Multiplicative in the usual sense (line 64); values in `ℂ`, not necessarily bounded. -/
def MultC (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n

/-- (eq:density), line 126. -/
def Density (F : ℕ → ℝ) (δ E0 x : ℝ) : Prop :=
  ∀ y y' : ℝ, 2 ≤ y → y < y' → y' ≤ x →
    δ * Real.log (Real.log y' / Real.log y) - E0 ≤
      ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), F q / (q : ℝ)

/-- Theorem thm:weighted, the form of Theorem thm:mobius (lines 123-132). -/
def WMobBody : Prop :=
  ∀ (C : ℕ) (E0 η : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), 1 ≤ C → 0 ≤ E0 → 0 < η → η < 1 / 2 → 1 ≤ a1 → 1 ≤ a2 →
    (a1 : ℤ) * b2 ≠ (a2 : ℤ) * b1 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (F : ℕ → ℝ) (δ : ℝ) (f g : ℕ → ℂ),
      Trunc.MultNN F → (∀ n : ℕ, 1 ≤ n → F n ≤ (TypeI.tau C n : ℝ)) → 0 ≤ δ → δ ≤ (C : ℝ) →
      Density F δ E0 x → MultC f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ F n) → Mob.MultD g →
      (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - η)) < (p : ℝ) → g p = -1) →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)‖ ≤
        K * x * Real.log x ^ (-1 - δ / 2 + η) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ))

/-- Theorem thm:weighted, the form of Theorem thm:cramer (lines 123-132). -/
def WCramBody : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ B0 : ℝ, ∀ (E0 η : ℝ) (fa : ℕ) (ν : ℤ), 0 ≤ E0 → 0 < η → η < 1 / 2 → 1 ≤ fa → ν ≠ 0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (F : ℕ → ℝ) (δ : ℝ) (f : ℕ → ℂ) (w : ℝ),
      Trunc.MultNN F → (∀ n : ℕ, 1 ≤ n → F n ≤ (TypeI.tau C n : ℝ)) → 0 ≤ δ → δ ≤ (C : ℝ) →
      Density F δ E0 x → MultC f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ F n) →
      Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (p : ℤ) + ν) -
          ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ ≤
        K * x * Real.log x ^ (-1 - δ / 2 + η) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ))

/-- Theorem thm:divisor, the form of Theorem thm:mobius (lines 102-104). -/
def DivMobBody : Prop :=
  ∀ (C : ℕ) (η : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), 1 ≤ C → 0 < η → η < 1 / 2 → 1 ≤ a1 → 1 ≤ a2 →
    (a1 : ℤ) * b2 ≠ (a2 : ℤ) * b1 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ f g : ℕ → ℂ,
      MultC f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ)) → Mob.MultD g →
      (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - η)) < (p : ℝ) → g p = -1) →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)‖ ≤
        K * x * Real.log x ^ ((C : ℝ) * (1 / 2 + η) - 1)

/-- Theorem thm:divisor, the form of Theorem thm:cramer (lines 102-104). -/
def DivCramBody : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ B0 : ℝ, ∀ (η : ℝ) (fa : ℕ) (ν : ℤ), 0 < η → η < 1 / 2 → 1 ≤ fa → ν ≠ 0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (f : ℕ → ℂ) (w : ℝ),
      MultC f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ)) →
      Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (p : ℤ) + ν) -
          ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ ≤
        K * x * Real.log x ^ ((C : ℝ) * (1 / 2 + η) - 1)

/-- Pin (line 134): `F = 1`, `δ = 1` in thm:weighted gives Theorem thm:mobius. -/
def WGenMob : Prop := WMobBody → Mob.MobBody

/-- Pin (line 134): `F = 1`, `δ = 1` in thm:weighted gives Theorem thm:cramer. -/
def WGenCram : Prop := WCramBody → Cramer.CramerBody

/-- Pin: `C = 1` in thm:divisor gives Theorem thm:mobius. -/
def DivGenMob : Prop := DivMobBody → Mob.MobBody

/-- Pin: `C = 1` in thm:divisor gives Theorem thm:cramer. -/
def DivGenCram : Prop := DivCramBody → Cramer.CramerBody

/-- Target: Theorem thm:weighted, the form of Theorem thm:mobius. -/
def MainWMob : Prop :=
  Trunc.Body1 → Trunc.BrunBody → Trunc.DCClass → Trunc.DCMoment → Mob.VThree → WMobBody

/-- Target: Theorem thm:weighted, the form of Theorem thm:cramer. -/
def MainWCram : Prop :=
  Trunc.Body2 → Trunc.BrunBody → Trunc.DCClass → Trunc.DCMoment → Mob.VThree → WCramBody

/-- Target: Theorem thm:divisor, the form of Theorem thm:mobius, from Theorem thm:weighted. -/
def MainDMob : Prop := WMobBody → DivMobBody

/-- Target: Theorem thm:divisor, the form of Theorem thm:cramer, from Theorem thm:weighted. -/
def MainDCram : Prop := WCramBody → DivCramBody

end Weighted
