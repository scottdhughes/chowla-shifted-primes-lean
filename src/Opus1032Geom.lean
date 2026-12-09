import MobPlan

namespace Opus1032

/-- Dyadic endpoint geometry for one affine form (fixed statement; proof to be supplied). -/
theorem geom (a : ℕ) (b : ℤ) (ha : 1 ≤ a) (x y : ℝ) (hx : 1 ≤ x)
    (hy3 : x ^ (1 / 3 : ℝ) ≤ y / 2) (hyb : 2 * (1 + |(b : ℝ)|) ≤ y) (hyx : 2 * y ≤ x) :
    x ^ (1 / 3 : ℝ) ≤ (((a : ℤ) * (⌊y⌋₊ : ℤ) + b : ℤ) : ℝ) ∧
    (((a : ℤ) * (⌊y⌋₊ : ℤ) + b : ℤ) : ℝ) ≤ ((a + b.natAbs : ℕ) : ℝ) * x ∧
    (((a : ℤ) * (⌊y⌋₊ : ℤ) + b : ℤ) : ℝ) ≤ ((a + b.natAbs : ℕ) : ℝ) * y ∧
    (a : ℤ) * (⌊2 * y⌋₊ : ℤ) + b ≤ 2 * ((a : ℤ) * (⌊y⌋₊ : ℤ) + b) + ((a + b.natAbs : ℕ) : ℤ) ∧
    2 * ((a : ℤ) * (⌊y⌋₊ : ℤ) + b) ≤ (a : ℤ) * (⌊2 * y⌋₊ : ℤ) + b + ((a + b.natAbs : ℕ) : ℤ) ∧
    0 ≤ (a : ℤ) * (⌊y⌋₊ : ℤ) + b ∧
    (∀ n ∈ Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊, 0 < (a : ℤ) * (n : ℤ) + b) ∧
    ⌊y⌋₊ ≤ ⌊2 * y⌋₊ ∧
    (((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) ≤ 2 * y) := by
  have hbabs : 0 ≤ |(b : ℝ)| := abs_nonneg _
  have hy0 : 0 ≤ y := by linarith
  have hY1le : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy0
  have hY1gt : y < ((⌊y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one y
  have hY2le : ((⌊2 * y⌋₊ : ℕ) : ℝ) ≤ 2 * y := Nat.floor_le (by linarith)
  have h2Y1 : 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have hY2le' : ⌊2 * y⌋₊ ≤ 2 * ⌊y⌋₊ + 1 := by
    have h1 : ((⌊2 * y⌋₊ : ℕ) : ℝ) < ((2 * ⌊y⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 := by exact_mod_cast h1
    omega
  generalize ⌊y⌋₊ = Y1 at *
  generalize ⌊2 * y⌋₊ = Y2 at *
  have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  have haZ0 : (0 : ℤ) ≤ (a : ℤ) := by positivity
  have hbR : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hbZ : ((b.natAbs : ℕ) : ℤ) = |b| := Int.natCast_natAbs b
  have hb1 : (b : ℝ) ≤ |(b : ℝ)| := le_abs_self _
  have hb2 : -|(b : ℝ)| ≤ (b : ℝ) := neg_abs_le _
  have hbZ1 : b ≤ |b| := le_abs_self _
  have hbZ2 : -|b| ≤ b := neg_abs_le _
  have hY1nn : (0 : ℝ) ≤ (Y1 : ℝ) := Nat.cast_nonneg _
  have hA : (((a : ℤ) * (Y1 : ℤ) + b : ℤ) : ℝ) = (a : ℝ) * (Y1 : ℝ) + (b : ℝ) := by
    push_cast; ring
  have hD : ((a + b.natAbs : ℕ) : ℝ) = (a : ℝ) + |(b : ℝ)| := by rw [Nat.cast_add, hbR]
  have hDZ : ((a + b.natAbs : ℕ) : ℤ) = (a : ℤ) + |b| := by rw [Nat.cast_add, hbZ]
  have hx3nn : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith [hx]) _
  have hp1 : 0 ≤ ((a : ℝ) - 1) * (Y1 : ℝ) := mul_nonneg (by linarith) hY1nn
  have hp2 : 0 ≤ (a : ℝ) * (y - Y1) := mul_nonneg (by linarith) (by linarith)
  have hp3 : 0 ≤ |(b : ℝ)| * (y - 1) := mul_nonneg hbabs (by linarith)
  have hp4 : 0 ≤ ((a : ℝ) + |(b : ℝ)|) * (x - y) := mul_nonneg (by linarith) (by linarith)
  have hc1 : x ^ (1 / 3 : ℝ) ≤ (((a : ℤ) * (Y1 : ℤ) + b : ℤ) : ℝ) := by
    rw [hA]; nlinarith
  have hc3 : (((a : ℤ) * (Y1 : ℤ) + b : ℤ) : ℝ) ≤ ((a + b.natAbs : ℕ) : ℝ) * y := by
    rw [hA, hD]; nlinarith
  have hc2 : (((a : ℤ) * (Y1 : ℤ) + b : ℤ) : ℝ) ≤ ((a + b.natAbs : ℕ) : ℝ) * x := by
    rw [hD] at hc3 ⊢; nlinarith
  have hc6 : 0 ≤ (a : ℤ) * (Y1 : ℤ) + b := by
    have h0 : (0 : ℝ) ≤ (((a : ℤ) * (Y1 : ℤ) + b : ℤ) : ℝ) := le_trans hx3nn hc1
    exact_mod_cast h0
  have hZ1 : 2 * (Y1 : ℤ) ≤ (Y2 : ℤ) := by exact_mod_cast h2Y1
  have hZ2 : (Y2 : ℤ) ≤ 2 * (Y1 : ℤ) + 1 := by exact_mod_cast hY2le'
  have hq1 : 0 ≤ (a : ℤ) * (2 * (Y1 : ℤ) + 1 - Y2) := mul_nonneg haZ0 (by linarith)
  have hq2 : 0 ≤ (a : ℤ) * ((Y2 : ℤ) - 2 * Y1) := mul_nonneg haZ0 (by linarith)
  refine ⟨hc1, hc2, hc3, ?_, ?_, hc6, ?_, by omega, ?_⟩
  · rw [hDZ]; nlinarith
  · rw [hDZ]; nlinarith
  · intro n hn
    rw [Finset.mem_Ioc] at hn
    have h1 : ((Y1 : ℤ) + 1) ≤ (n : ℤ) := by have := hn.1; omega
    have h2 := mul_le_mul_of_nonneg_left h1 haZ0
    nlinarith
  · have h1 : ((Y2 - Y1 : ℕ) : ℝ) ≤ (Y2 : ℝ) := Nat.cast_le.mpr (Nat.sub_le Y2 Y1)
    linarith

end Opus1032
