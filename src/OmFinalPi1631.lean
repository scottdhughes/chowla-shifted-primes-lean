import OmFinalDefs

/-!
# `OmFinal.MainFinalPi` from `OmFinal.PNT` and `OmFinal.FinalBody` (route (P))

Imports `OmFinalDefs` only; no `--uses`. Part (ii) of `OmFinal.MainPin` is reproved inline (`mainPi_mul`, a `ring`
identity after unfolding), so the proof assumes no other node.

The argument. Fix `0 < a ≤ b < 3`, `ε > 0`, and put `δ = min (ε/4) (1/2)`, so `0 < δ ≤ 1/2` and `2δ ≤ ε(1 − δ)`.
Take `x1` from `FinalBody` at `(a, b, δ)`, `x2` from `PNT` at `δ`, and `x0 = max (max x1 x2) 2`. For `x ≥ x0` and an
admissible `k`, write `c = cnt k x`, `m = mainX k x`, `p = mainPi k x`, `q = π(⌊x⌋₊)`, `u = x / log x > 0`.
* `|c − m| ≤ δ m` forces `m ≥ 0` (`δ > 0`).
* `p u = m q` (MainPin (ii)), so `|p − m| u = m |q − u| ≤ m δ u`, hence `|p − m| ≤ δ m` and `p ≥ (1 − δ) m`.
* `|c − p| ≤ |c − m| + |m − p| ≤ 2 δ m ≤ ε (1 − δ) m ≤ ε p`.
No property of `G`, `Γ`, `cnt` or `shape` is used.
-/

namespace OmFinalPi1631

open OmFinal

/-- `OmFinal.MainPin` (ii), reproved: `mainPi k x · (x / log x) = mainX k x · π(⌊x⌋₊)` for every `k, x`. -/
theorem mainPi_mul (k : ℕ) (x : ℝ) :
    mainPi k x * (x / Real.log x) = mainX k x * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  unfold mainPi mainX
  ring

/-- The real inequality behind route (P): from `|c − m| ≤ δ m`, `|q − u| ≤ δ u` and `p u = m q` with `u > 0`,
`δ > 0`, `2δ ≤ ε(1 − δ)`, `ε > 0`, get `|c − p| ≤ ε p`. -/
theorem core {c m p u q δ ε : ℝ} (hu : 0 < u) (hδ : 0 < δ) (hε : 0 < ε)
    (hδε : 2 * δ ≤ ε * (1 - δ)) (hc : |c - m| ≤ δ * m) (hq : |q - u| ≤ δ * u)
    (hp : p * u = m * q) : |c - p| ≤ ε * p := by
  -- the FinalBody bound forces `m ≥ 0`
  have hm : 0 ≤ m := by
    have h0 : 0 ≤ δ * m := le_trans (abs_nonneg _) hc
    by_contra hneg
    have hlt : m < 0 := lt_of_not_ge hneg
    have : δ * m < 0 := mul_neg_of_pos_of_neg hδ hlt
    linarith
  -- `|p − m| ≤ δ m`
  have hpm : |p - m| ≤ δ * m := by
    have h1 : (p - m) * u = m * (q - u) := by linear_combination hp
    have h2 : |p - m| * u ≤ (δ * m) * u := by
      calc |p - m| * u = |(p - m) * u| := by rw [abs_mul, abs_of_pos hu]
        _ = |m * (q - u)| := by rw [h1]
        _ = m * |q - u| := by rw [abs_mul, abs_of_nonneg hm]
        _ ≤ m * (δ * u) := mul_le_mul_of_nonneg_left hq hm
        _ = (δ * m) * u := by ring
    exact le_of_mul_le_mul_right h2 hu
  -- `p ≥ (1 − δ) m`
  have hplow : (1 - δ) * m ≤ p := by
    have h3 := (abs_le.mp hpm).1
    linarith
  calc |c - p| ≤ |c - m| + |m - p| := abs_sub_le c m p
    _ ≤ δ * m + δ * m := add_le_add hc (by rw [abs_sub_comm]; exact hpm)
    _ = (2 * δ) * m := by ring
    _ ≤ (ε * (1 - δ)) * m := mul_le_mul_of_nonneg_right hδε hm
    _ = ε * ((1 - δ) * m) := by ring
    _ ≤ ε * p := mul_le_mul_of_nonneg_left hplow hε.le

/-- TARGET `OmFinal.MainFinalPi := OmFinal.PNT → OmFinal.FinalBody → OmFinal.FinalPiBody`. -/
theorem mainFinalPi : OmFinal.MainFinalPi := by
  unfold OmFinal.MainFinalPi
  intro hPNT hFB
  unfold OmFinal.PNT at hPNT
  unfold OmFinal.FinalBody at hFB
  unfold OmFinal.FinalPiBody
  intro a b ε ha hab hb hε
  have hδpos : 0 < min (ε / 4) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
  have hδ4 : min (ε / 4) (1 / 2 : ℝ) ≤ ε / 4 := min_le_left _ _
  have hδ2 : min (ε / 4) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hδε : 2 * min (ε / 4) (1 / 2 : ℝ) ≤ ε * (1 - min (ε / 4) (1 / 2 : ℝ)) := by
    have h4 : 0 ≤ ε * (1 / 2 - min (ε / 4) (1 / 2 : ℝ)) := mul_nonneg hε.le (by linarith)
    nlinarith
  obtain ⟨x1, hx1⟩ := hFB a b (min (ε / 4) (1 / 2)) ha hab hb hδpos
  obtain ⟨x2, hx2⟩ := hPNT (min (ε / 4) (1 / 2)) hδpos
  refine ⟨max (max x1 x2) 2, ?_⟩
  intro x hx k hk1 hk2
  have hxx1 : x1 ≤ x := le_trans (le_trans (le_max_left x1 x2) (le_max_left _ 2)) hx
  have hxx2 : x2 ≤ x := le_trans (le_trans (le_max_right x1 x2) (le_max_left _ 2)) hx
  have hx2' : (2 : ℝ) ≤ x := le_trans (le_max_right _ 2) hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hu : 0 < x / Real.log x := div_pos (by linarith) hL
  exact core hu hδpos hε hδε (hx1 x hxx1 k hk1 hk2) (hx2 x hxx2) (mainPi_mul k x)

end OmFinalPi1631
