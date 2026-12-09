import WeightedDefs

/-!
# PinDivGen1235: the pin `Weighted.DivGenMob` (WMob)

`DivMobBody → Mob.MobBody`: Theorem thm:divisor at `C = 1` gives back Theorem thm:mobius.

At `C = 1`, `TypeI.tau 1 n = (ζ ^ 1) n = ζ n = 1` for `n ≥ 1`, so `‖f n‖ ≤ 1` is the hypothesis
`‖f n‖ ≤ d_1(n)` of `DivMobBody` on the positive integers, and `MultC f` is the first two parts of
`Mob.MultD f`. The exponent is `1 · (1/2 + η) − 1 = −1/2 + η`. The constants `K, x0` of `DivMobBody` at
`(C, η, a1, a2, b1, b2) = (1, η, a1, a2, b1, b2)` serve unchanged. Fresh namespace `Fable1235Div`.
-/

namespace Fable1235Div

/-- `d_1(n) = 1` for `n ≥ 1`. -/
theorem tau_one_eq {n : ℕ} (hn : 1 ≤ n) : TypeI.tau 1 n = 1 := by
  unfold TypeI.tau
  rw [pow_one, ArithmeticFunction.zeta_apply]
  split_ifs with h
  · omega
  · rfl

theorem tau_one_real {n : ℕ} (hn : 1 ≤ n) : (TypeI.tau 1 n : ℝ) = 1 := by
  rw [tau_one_eq hn, Nat.cast_one]

/-- The pin `Weighted.DivGenMob`. -/
theorem divGenMob : Weighted.DivGenMob := by
  intro hD η a1 a2 b1 b2 hη0 hη1 ha1 ha2 hab
  obtain ⟨K, x0, hK⟩ := hD 1 η a1 a2 b1 b2 le_rfl hη0 hη1 ha1 ha2 hab
  refine ⟨K, x0, fun x hx f g hf hg hgp => ?_⟩
  have h := hK x hx f g ⟨hf.1, hf.2.1⟩
    (fun n hn => by rw [tau_one_real hn]; exact hf.2.2 n) hg hgp
  have he : ((1 : ℕ) : ℝ) * (1 / 2 + η) - 1 = -(1 / 2 : ℝ) + η := by
    rw [Nat.cast_one]; ring
  rw [he] at h
  exact h

end Fable1235Div
