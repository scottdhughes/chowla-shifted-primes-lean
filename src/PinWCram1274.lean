import WeightedDefs
import RecipAbs1218

/-!
# PinWCram1274: the pin `Weighted.WGenCram` (WCram)

`Weighted.WCramBody → Cramer.CramerBody`: Theorem thm:weighted in the form of Theorem thm:cramer, at `C = 1`,
`F = 1`, `δ = 1`, gives back Theorem thm:cramer (line 134).

Binders, frozen text against frozen text (`WeightedDefs.WCramBody`, `CramerDefs.CramerBody`):
* `CramerBody` binds `B0` first, before `η, fa, ν`. `WCramBody` binds `B0` after `C` only, so at `C = 1` its `B0`
 depends on nothing; it is used as the `B0` of `CramerBody`.
* `η, fa, ν` with `0 < η`, `η < 1/2`, `1 ≤ fa`, `ν ≠ 0`: the same in both. `WCramBody` also binds `E0 ≥ 0` there;
 it is taken to be `2D`, an absolute constant.
* The constant and threshold (`K, x0` in `WCramBody`, `C, x0` in `CramerBody`) come after `η, fa, ν` in both;
 they are taken to be `|K| e^D` and `max x0 2`.
* `f` and `w` come after `x` in both (`WCramBody` also binds `F, δ` there; they are `1, 1`). The range of `w`,
 `L^B0 ≤ w ≤ exp(L^(1/2))`, is the same text with the same `B0`, and so are the two sums.
* `Mob.MultD f` gives `MultC f` (its first two parts) and `‖f n‖ ≤ 1 = F n` (its third part).

Input: `Opus1218S2.recipAbs : TruncPlan.RecipAbs` (file RecipAbs1218 of the trunc pack, unchanged): there is
`D` with `|∑_{p ≤ y} 1/p − log log y| ≤ D` for every real `y ≥ 2`. Then `D ≥ 0` (at `y = 2`), and
* `Density 1 1 (2D) x` at every `x`: the primes `y < q ≤ y'` are the primes `≤ ⌊y'⌋` minus the primes `≤ ⌊y⌋`;
* `exp (∑_{q ≤ x} 1/q) ≤ e^D log x` for `x ≥ 2`.
So the bound `K x L^{−1−1/2+η} exp(∑_{q ≤ x} 1/q)` of `WCramBody` is at most `|K| e^D x L^{−1/2+η}`.
Fresh namespace `Fable1274WCram`.
-/

namespace Fable1274WCram

open Finset

/-- For `0 ≤ y ≤ y'`: the reciprocal sum over the primes `y < q ≤ y'` is the difference of the two partial
sums. -/
theorem recip_between (y y' : ℝ) (hy : 0 ≤ y) (hyy : y ≤ y') :
    ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), (1 : ℝ) / (q : ℝ) =
      ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) -
        ∑ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
  have hA : (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)) =
      ((Icc 1 ⌊y'⌋₊).filter Nat.Prime).filter (fun q : ℕ => y < (q : ℝ)) := by
    ext q
    simp only [Finset.mem_filter, and_assoc]
  have hB : ((Icc 1 ⌊y'⌋₊).filter Nat.Prime).filter (fun q : ℕ => ¬ y < (q : ℝ)) =
      (Icc 1 ⌊y⌋₊).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, hp⟩, hq⟩
      exact ⟨⟨h1, Nat.le_floor hq⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨⟨h1, le_trans h2 (Nat.floor_le_floor hyy)⟩, hp⟩,
        le_trans (Nat.cast_le.mpr h2) (Nat.floor_le hy)⟩
  have h := Finset.sum_filter_add_sum_filter_not ((Icc 1 ⌊y'⌋₊).filter Nat.Prime)
    (fun q : ℕ => y < (q : ℝ)) (fun q : ℕ => (1 : ℝ) / (q : ℝ))
  rw [← hA, hB] at h
  linarith

/-- `d_1(n) = 1` for `n ≥ 1`. -/
theorem tau_one_nat (n : ℕ) (hn : 1 ≤ n) : TypeI.tau 1 n = 1 := by
  unfold TypeI.tau
  rw [pow_one, ArithmeticFunction.zeta_apply_ne (show n ≠ 0 by omega)]

/-- `F = 1` satisfies (eq:density) with `δ = 1` and `E0 = 2D`, at every `x`. -/
theorem density_one (D : ℝ)
    (hD : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D)
    (x : ℝ) : Weighted.Density (fun _ : ℕ => (1 : ℝ)) 1 (2 * D) x := by
  intro y y' hy hyy' _
  show (1 : ℝ) * Real.log (Real.log y' / Real.log y) - 2 * D ≤
    ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), (1 : ℝ) / (q : ℝ)
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hly' : 0 < Real.log y' := Real.log_pos (by linarith)
  obtain ⟨h1, h2⟩ := abs_le.mp (hD y hy)
  obtain ⟨h3, h4⟩ := abs_le.mp (hD y' (by linarith))
  rw [recip_between y y' (by linarith) hyy'.le, Real.log_div hly'.ne' hly.ne', one_mul]
  linarith

/-- `exp (∑_{q ≤ x} 1/q) ≤ e^D log x` for `x ≥ 2`. -/
theorem exp_recip_le (D : ℝ)
    (hD : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D)
    (x : ℝ) (hx : 2 ≤ x) :
    Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) ≤ Real.exp D * Real.log x := by
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have h := (abs_le.mp (hD x hx)).2
  calc Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))
      ≤ Real.exp (D + Real.log (Real.log x)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp D * Real.log x := by rw [Real.exp_add, Real.exp_log hlx]

/-- The pin `Weighted.WGenCram`. -/
theorem wGenCram : Weighted.WGenCram := by
  intro hW
  obtain ⟨B0, hB0⟩ := hW 1 le_rfl
  obtain ⟨D, hD⟩ := Opus1218S2.recipAbs
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD 2 le_rfl)
  refine ⟨B0, fun η fa ν hη0 hη1 hfa hν => ?_⟩
  obtain ⟨K, x0, hK⟩ := hB0 (2 * D) η fa ν (by linarith) hη0 hη1 hfa hν
  refine ⟨|K| * Real.exp D, max x0 2, fun x hx f w hf hw1 hw2 => ?_⟩
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hF : Trunc.MultNN (fun _ : ℕ => (1 : ℝ)) :=
    ⟨rfl, fun _ _ _ => (one_mul 1).symm, fun _ => zero_le_one⟩
  have hFtau : ∀ n : ℕ, 1 ≤ n → (fun _ : ℕ => (1 : ℝ)) n ≤ (TypeI.tau 1 n : ℝ) := by
    intro n hn
    rw [tau_one_nat n hn, Nat.cast_one]
  have h := hK x hx0 (fun _ : ℕ => (1 : ℝ)) 1 f w hF hFtau zero_le_one (by norm_num)
    (density_one D hD x) ⟨hf.1, hf.2.1⟩ (fun n _ => hf.2.2 n) hw1 hw2
  have hS := exp_recip_le D hD x hx2
  have hP : 0 ≤ Real.log x ^ (-1 - (1 : ℝ) / 2 + η) := Real.rpow_nonneg hlx.le _
  have hE : 0 ≤ Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) :=
    (Real.exp_pos _).le
  have hpow : Real.log x ^ (-1 - (1 : ℝ) / 2 + η) * Real.log x =
      Real.log x ^ (-(1 / 2 : ℝ) + η) := by
    rw [← Real.rpow_add_one hlx.ne']
    congr 1
    ring
  have hKx : K * x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) ≤
      |K| * x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) hxpos.le) hP
  have hKx0 : 0 ≤ |K| * x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) :=
    mul_nonneg (mul_nonneg (abs_nonneg K) hxpos.le) hP
  calc _ ≤ K * x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) := h
    _ ≤ |K| * x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hKx hE
    _ ≤ |K| * x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) * (Real.exp D * Real.log x) :=
        mul_le_mul_of_nonneg_left hS hKx0
    _ = |K| * Real.exp D * x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
        rw [← hpow]
        ring

end Fable1274WCram
