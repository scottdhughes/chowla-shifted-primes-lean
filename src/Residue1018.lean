import Mathlib

noncomputable section
open scoped BigOperators
namespace SieveProbe1018

/-- One residue class has discrepancy at most one on every natural interval,
including reversed endpoints. This uses rational floors, with no floating arithmetic. -/
theorem residue_error (Y1 Y2 d v : ℕ) (hd : 0 < d) :
    |((((Finset.Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℕ) : ℝ) -
      ((Y2 - Y1 : ℕ) : ℝ) / d| ≤ 1 := by
  have hq : |((((Finset.Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℕ) : ℚ) -
      ((Y2 - Y1 : ℕ) : ℚ) / d| ≤ 1 := by
    by_cases hle : Y1 ≤ Y2
    · have hdq : (0 : ℚ) < d := by exact_mod_cast hd
      have hxy : ((Y1 : ℚ) - v) / d ≤ ((Y2 : ℚ) - v) / d := by gcongr
      have hc := Nat.Ioc_filter_modEq_card Y1 Y2 hd v
      rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))] at hc
      have hcq : (((Finset.Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℚ) =
          (⌊((Y2 : ℚ) - v) / d⌋ : ℚ) - (⌊((Y1 : ℚ) - v) / d⌋ : ℚ) := by
        exact_mod_cast hc
      have hx1 := Int.floor_le (((Y1 : ℚ) - v) / d)
      have hx2 := Int.lt_floor_add_one (((Y1 : ℚ) - v) / d)
      have hy1 := Int.floor_le (((Y2 : ℚ) - v) / d)
      have hy2 := Int.lt_floor_add_one (((Y2 : ℚ) - v) / d)
      rw [hcq, Nat.cast_sub hle, abs_le]
      have heq : ((Y2 : ℚ) - Y1) / d =
          ((Y2 : ℚ) - v) / d - ((Y1 : ℚ) - v) / d := by ring
      rw [heq]
      constructor <;> linarith
    · have he : Finset.Ioc Y1 Y2 = ∅ := Finset.Ioc_eq_empty (by omega)
      simp [he, Nat.sub_eq_zero_of_le (by omega : Y2 ≤ Y1)]
  have hreal := (Rat.cast_le (K := ℝ)).mpr hq
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using hreal

/-- An affine equation with invertible leading coefficient has one root modulo d.
No positivity assumption on b or on the affine value is needed. -/
theorem affine_residue (d a : ℕ) (b : ℤ) (hd : 0 < d) (ha : Nat.Coprime a d) :
    ∃ v : ℕ, ∀ n : ℕ, ((d : ℤ) ∣ (a : ℤ) * n + b ↔ Nat.ModEq d n v) := by
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let z : ZMod d := -(a : ZMod d)⁻¹ * (b : ZMod d)
  refine ⟨z.val, fun n => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have hi : (a : ZMod d) * (a : ZMod d)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one a ha
  constructor
  · intro hn
    dsimp [z]
    calc
      (n : ZMod d) = (a : ZMod d)⁻¹ * ((a : ZMod d) * n) := by
        calc _ = 1 * (n : ZMod d) := by ring
             _ = _ := by rw [← hi]; ring
      _ = _ := by rw [eq_neg_of_add_eq_zero_left hn]; ring
  · intro hn
    rw [hn]
    dsimp [z]
    calc _ = -((a : ZMod d) * (a : ZMod d)⁻¹) * (b : ZMod d) + b := by ring
         _ = 0 := by rw [hi]; ring

theorem affine_error (Y1 Y2 d a : ℕ) (b : ℤ) (hd : 0 < d) (ha : Nat.Coprime a d) :
    |(((Finset.Ioc Y1 Y2).filter (fun n : ℕ => (d : ℤ) ∣ (a : ℤ) * n + b)).card : ℝ) -
      ((Y2 - Y1 : ℕ) : ℝ) / d| ≤ 1 := by
  obtain ⟨v, hv⟩ := affine_residue d a b hd ha
  simpa only [hv] using residue_error Y1 Y2 d v hd

end SieveProbe1018
