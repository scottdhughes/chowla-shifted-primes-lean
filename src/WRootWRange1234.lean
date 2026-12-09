import WRootWLocal1234
import WRootWParams1234

/-! Draft: the analytic part of one range `(y, 2y]` of the MainWMob root. The
bounds `U`, `E`, `V`, `R` of `local_split_W` are turned into `B y` with `B = H L^{−1−δ/2+η} Z`,
`Z = exp(∑_{q≤x} F(q)/q)`, using `Z ≥ e^{−E0} L^δ` (from `WPlan.DensityTotal`) for the marked and the
exceptional parts, and `exponent_unmarked` for the unmarked part. -/

open scoped BigOperators
open Finset

namespace WRootW1234

/-- `Z ≥ e^{−E0} L^δ` gives `L^{−1+η} ≤ e^{E0} L^{−1−δ/2+η} Z` (`δ ≥ 0`, `L ≥ 1`). -/
lemma absorb (L δ η E0 Z : ℝ) (hL : 1 ≤ L) (hδ : 0 ≤ δ) (hZ : Real.exp (-E0) * L ^ δ ≤ Z) :
    L ^ (-1 + η) ≤ Real.exp E0 * (L ^ (-1 - δ / 2 + η) * Z) := by
  have hLpos : 0 < L := by linarith
  have h1 : L ^ (-1 + η) ≤ L ^ (-1 + δ / 2 + η) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h2 : L ^ (-1 + δ / 2 + η) = L ^ (-1 - δ / 2 + η) * L ^ δ := by
    rw [← Real.rpow_add hLpos]
    congr 1
    ring
  have h3 : L ^ (-1 - δ / 2 + η) * L ^ δ ≤ Real.exp E0 * (L ^ (-1 - δ / 2 + η) * Z) := by
    have hZ' : L ^ δ ≤ Real.exp E0 * Z := by
      have := mul_le_mul_of_nonneg_left hZ (Real.exp_pos E0).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    calc L ^ (-1 - δ / 2 + η) * L ^ δ ≤ L ^ (-1 - δ / 2 + η) * (Real.exp E0 * Z) :=
          mul_le_mul_of_nonneg_left hZ' (Real.rpow_nonneg hLpos.le _)
      _ = _ := by ring
  linarith

/-- `exp(∑_{q≤x} F(q)/q) ≥ e^{−E0} L^δ` from `WPlan.DensityTotal` (`log 2 ≤ 1`). -/
lemma total_lower (hDT : WPlan.DensityTotal) (F : ℕ → ℝ) (δ E0 x : ℝ) (hF : ∀ n, 0 ≤ F n) (hx : 2 < x)
    (hδ : 0 ≤ δ) (hD : Weighted.Density F δ E0 x) :
    Real.exp (-E0) * Real.log x ^ δ ≤
      Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) := by
  have h := hDT F δ E0 x hF hx hD
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hmono : Real.log x ^ δ ≤ (Real.log x / Real.log 2) ^ δ := by
    apply Real.rpow_le_rpow hL.le _ hδ
    rw [le_div_iff₀ hl2]
    nlinarith
  calc Real.exp (-E0) * Real.log x ^ δ ≤ Real.exp (-E0) * (Real.log x / Real.log 2) ^ δ :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
    _ ≤ _ := h

/-- The unmarked sums at scale `y` (step (6) at scale `y`, then the comparison with scale `x`): if the sum is at most
`KU (y / log y) exp(∑_{q≤y} F/q − ∑_{q≤y, q∈P} F/q)`, every prime of `P` is at most `y`, `y ≤ x` and
`log y ≥ L/3 > 0`, then it is at most `max KU 0 · 3 (y/L) · Z · exp(−∑_{q∈P} F(q)/q)`. -/
lemma unmarked_scale (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (x y KU S : ℝ) (hyx : y ≤ x) (hy0 : 0 < y) (hPy : ∀ p ∈ P, (p : ℝ) ≤ y)
    (hL : 0 < Real.log x) (hlog : Real.log x / 3 ≤ Real.log y)
    (hS : S ≤ KU * (y / Real.log y) *
      Real.exp (∑ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, F q / (q : ℝ) -
        ∑ q ∈ (Icc 1 ⌊y⌋₊).filter (fun q : ℕ => q.Prime ∧ q ∈ P), F q / (q : ℝ))) :
    S ≤ max KU 0 * (3 * (y / Real.log x)) *
      (Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) *
        Real.exp (-(∑ q ∈ P, F q / (q : ℝ)))) := by
  have hly : 0 < Real.log y := by linarith
  have hfilt : (Icc 1 ⌊y⌋₊).filter (fun q : ℕ => q.Prime ∧ q ∈ P) = P := by
    ext q
    simp only [mem_filter, mem_Icc]
    constructor
    · intro h
      exact h.2.2
    · intro hq
      have hp := hP q hq
      refine ⟨⟨hp.one_le, Nat.le_floor (hPy q hq)⟩, hp, hq⟩
  have hsub : (Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ (Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    intro q hq
    simp only [mem_filter, mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.floor_mono hyx)⟩, hq.2⟩
  have hsum : ∑ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, F q / (q : ℝ) ≤
      ∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => div_nonneg (hF q) (Nat.cast_nonneg q))
  have hratio : y / Real.log y ≤ 3 * (y / Real.log x) := by
    rw [div_le_iff₀ hly]
    have : 3 * (y / Real.log x) * Real.log y ≥ 3 * (y / Real.log x) * (Real.log x / 3) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have he : 3 * (y / Real.log x) * (Real.log x / 3) = y := by field_simp
    linarith
  rw [hfilt] at hS
  have hexp : Real.exp (∑ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, F q / (q : ℝ) - ∑ q ∈ P, F q / (q : ℝ)) ≤
      Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) *
        Real.exp (-(∑ q ∈ P, F q / (q : ℝ))) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc S ≤ KU * (y / Real.log y) *
        Real.exp (∑ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, F q / (q : ℝ) - ∑ q ∈ P, F q / (q : ℝ)) := hS
    _ ≤ max KU 0 * (y / Real.log y) *
        Real.exp (∑ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, F q / (q : ℝ) - ∑ q ∈ P, F q / (q : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max KU 0 * (3 * (y / Real.log x)) *
        (Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) *
          Real.exp (-(∑ q ∈ P, F q / (q : ℝ)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hratio (le_max_right _ _)) hexp
          (Real.exp_pos _).le (mul_nonneg (le_max_right _ _) (by positivity))

end WRootW1234
