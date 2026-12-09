import WeightedDefs
import RecipAbs1218

/-!
# PinWGen1235: the pin `Weighted.WGenMob` (WMob)

`WMobBody → Mob.MobBody`: Theorem thm:weighted at `F = 1`, `δ = 1`, `C = 1` gives back Theorem thm:mobius
(line 134).

Input: `Opus1218S2.recipAbs : TruncPlan.RecipAbs` (file RecipAbs1218 of the trunc pack, unchanged): there is
`D` with `|∑_{p ≤ y} 1/p − log log y| ≤ D` for every real `y ≥ 2`. Then `D ≥ 0` (take `y = 2`) and:
* `Density 1 1 (2D) x` for every `x`: for `2 ≤ y < y'`, the primes `≤ ⌊y'⌋` split into those `> y` and those
 `≤ ⌊y⌋`, so the sum over `y < q ≤ y'` is `S(y') − S(y) ≥ log log y' − log log y − 2D`, and
 `log (log y' / log y) = log log y' − log log y` (`log y, log y' > 0`).
* `exp (∑_{q ≤ x} 1/q) ≤ exp (log log x + D) = e^D log x` for `x ≥ 2`.
So `WMobBody` at `(C, E0, η, a1, a2, b1, b2) = (1, 2D, η, a1, a2, b1, b2)`, with `F = 1` (`F ≤ d_1 = 1` on the
positive integers), `δ = 1`, gives `‖∑‖ ≤ K x L^{−3/2+η} e^D L = K e^D x L^{−1/2+η}`; the constant of `MobBody`
is `|K| e^D` and its threshold `max x0 2`. Fresh namespace `Fable1235WGen`.
-/

namespace Fable1235WGen

open Finset

/-- For `0 ≤ y ≤ y'`: the primes `≤ ⌊y'⌋` are those `> y` and those `≤ ⌊y⌋`. -/
theorem prime_sum_split (y y' : ℝ) (hy : 0 ≤ y) (hyy : y ≤ y') :
    ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) =
      ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), (1 : ℝ) / (q : ℝ) +
        ∑ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
  rw [← Finset.sum_union]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hq : y < (q : ℝ)
      · exact Or.inl ⟨⟨h1, h2⟩, hp, hq⟩
      · exact Or.inr ⟨⟨h1, Nat.le_floor (le_of_not_gt hq)⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp, _⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2⟩, hp⟩
      · exact ⟨⟨h1, le_trans h2 (Nat.floor_le_floor hyy)⟩, hp⟩
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq1 hq2
    have h3 : (q : ℝ) ≤ y := le_trans (Nat.cast_le.mpr hq2.1.2) (Nat.floor_le hy)
    linarith [hq1.2.2]

/-- `d_1(n) = 1` for `n ≥ 1`. -/
theorem tau_one_eq {n : ℕ} (hn : 1 ≤ n) : TypeI.tau 1 n = 1 := by
  unfold TypeI.tau
  rw [pow_one, ArithmeticFunction.zeta_apply]
  split_ifs with h
  · omega
  · rfl

/-- `F = 1` satisfies (eq:density) with `δ = 1`, `E0 = 2D`, at every `x`. -/
theorem density_one (D : ℝ)
    (hD : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D)
    (x : ℝ) : Weighted.Density (fun _ : ℕ => (1 : ℝ)) 1 (2 * D) x := by
  intro y y' hy hyy' _
  have hy' : 2 ≤ y' := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hly' : 0 < Real.log y' := Real.log_pos (by linarith)
  have h1 := abs_le.mp (hD y hy)
  have h2 := abs_le.mp (hD y' hy')
  have hs := prime_sum_split y y' (by linarith) hyy'.le
  rw [Real.log_div hly'.ne' hly.ne', one_mul]
  show Real.log (Real.log y') - Real.log (Real.log y) - 2 * D ≤
    ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), (1 : ℝ) / (q : ℝ)
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- The pin `Weighted.WGenMob`. -/
theorem wGenMob : Weighted.WGenMob := by
  intro hW η a1 a2 b1 b2 hη0 hη1 ha1 ha2 hab
  obtain ⟨D, hD⟩ := Opus1218S2.recipAbs
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD 2 le_rfl)
  obtain ⟨K, x0, hK⟩ := hW 1 (2 * D) η a1 a2 b1 b2 le_rfl (by linarith) hη0 hη1 ha1 ha2 hab
  refine ⟨|K| * Real.exp D, max x0 2, fun x hx f g hf hg hgp => ?_⟩
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hF : Trunc.MultNN (fun _ : ℕ => (1 : ℝ)) :=
    ⟨rfl, fun _ _ _ => (mul_one 1).symm, fun _ => zero_le_one⟩
  have hFtau : ∀ n : ℕ, 1 ≤ n → (fun _ : ℕ => (1 : ℝ)) n ≤ (TypeI.tau 1 n : ℝ) := by
    intro n hn
    rw [tau_one_eq hn, Nat.cast_one]
  have h := hK x hx0 (fun _ : ℕ => (1 : ℝ)) 1 f g hF hFtau zero_le_one (by norm_num)
    (density_one D hD x) ⟨hf.1, hf.2.1⟩ (fun n _ => hf.2.2 n) hg hgp
  have hS : Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) ≤
      Real.log x * Real.exp D := by
    have h3 := (abs_le.mp (hD x hx2)).2
    calc Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))
        ≤ Real.exp (Real.log (Real.log x) + D) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.log x * Real.exp D := by rw [Real.exp_add, Real.exp_log hlx]
  have hP : 0 ≤ Real.log x ^ (-1 - (1 : ℝ) / 2 + η) := Real.rpow_nonneg hlx.le _
  have hE : 0 ≤ Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) :=
    (Real.exp_pos _).le
  have hrpow : Real.log x ^ (-1 - (1 : ℝ) / 2 + η) * Real.log x =
      Real.log x ^ (-(1 / 2 : ℝ) + η) := by
    rw [← Real.rpow_add_one hlx.ne']
    congr 1
    ring
  calc _ ≤ K * x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) := h
    _ ≤ |K| * x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hE
        apply mul_le_mul_of_nonneg_right _ hP
        exact mul_le_mul_of_nonneg_right (le_abs_self K) hxpos.le
    _ ≤ |K| * x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) * (Real.log x * Real.exp D) := by
        apply mul_le_mul_of_nonneg_left hS
        exact mul_nonneg (mul_nonneg (abs_nonneg K) hxpos.le) hP
    _ = |K| * Real.exp D * x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
        rw [← hrpow]
        ring

end Fable1235WGen
