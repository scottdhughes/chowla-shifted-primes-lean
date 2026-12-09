import WeightedDefs

/-!
# PinDivCram1274: the pin `Weighted.DivGenCram` (WCram)

`Weighted.DivCramBody → Cramer.CramerBody`: Theorem thm:divisor in the form of Theorem thm:cramer, at `C = 1`,
gives back Theorem thm:cramer.

Binders, frozen text against frozen text (`WeightedDefs.DivCramBody`, `CramerDefs.CramerBody`):
* `CramerBody` binds `B0` first; `DivCramBody` binds `B0` after `C` only, so at `C = 1` it depends on nothing and
 is used as the `B0` of `CramerBody`.
* `η, fa, ν` with `0 < η`, `η < 1/2`, `1 ≤ fa`, `ν ≠ 0`: the same in both, in the same order.
* `K, x0` (`C, x0` in `CramerBody`) come after `η, fa, ν` in both; `DivCramBody`'s serve unchanged.
* `f, w` come after `x` in both; the range of `w` and the two sums are the same text, with the same `B0`.
* At `C = 1`, `TypeI.tau 1 n = (ζ ^ 1) n = ζ n = 1` for `n ≥ 1`, so `‖f n‖ ≤ d_1(n)` on the positive integers is
 the third part of `Mob.MultD f`, and `MultC f` is its first two parts.
* The exponent is `1 · (1/2 + η) − 1 = −1/2 + η`.
Fresh namespace `Fable1274DivCram`.
-/

namespace Fable1274DivCram

/-- `d_1(n) = 1` for `n ≥ 1`, as a real number. -/
theorem tau_one_cast (n : ℕ) (hn : 1 ≤ n) : (TypeI.tau 1 n : ℝ) = 1 := by
  unfold TypeI.tau
  rw [pow_one, ArithmeticFunction.zeta_apply_ne (show n ≠ 0 by omega), Nat.cast_one]

/-- The exponent of `DivCramBody` at `C = 1`. -/
theorem exponent_one (η : ℝ) : ((1 : ℕ) : ℝ) * (1 / 2 + η) - 1 = -(1 / 2 : ℝ) + η := by
  rw [Nat.cast_one]
  ring

/-- The pin `Weighted.DivGenCram`. -/
theorem divGenCram : Weighted.DivGenCram := by
  intro hDiv
  obtain ⟨B0, hB0⟩ := hDiv 1 le_rfl
  refine ⟨B0, fun η fa ν hη0 hη1 hfa hν => ?_⟩
  obtain ⟨K, x0, hK⟩ := hB0 η fa ν hη0 hη1 hfa hν
  refine ⟨K, x0, fun x hx f w hf hw1 hw2 => ?_⟩
  have hbound : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau 1 n : ℝ) := by
    intro n hn
    rw [tau_one_cast n hn]
    exact hf.2.2 n
  have h := hK x hx f w ⟨hf.1, hf.2.1⟩ hbound hw1 hw2
  rw [exponent_one η] at h
  exact h

end Fable1274DivCram
