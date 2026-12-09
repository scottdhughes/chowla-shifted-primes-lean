import MobPlan

open scoped BigOperators
namespace MobRootLocal1029

lemma dil_positive (a b : ℕ) (ha : 1 ≤ a) : 1 ≤ MobPlan.dil a b := by
  unfold MobPlan.dil
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
  have hd := Nat.gcd_dvd_left a b
  have hle : Nat.gcd a b ≤ a := Nat.le_of_dvd (by omega) hd
  exact (Nat.le_div_iff_mul_le hg).mpr (by simpa using hle)

lemma delta_nonzero (a1 a2 : ℕ) (b1 b2 : ℤ)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hne : (a1 : ℤ) * b2 ≠ (a2 : ℤ) * b1) : MobPlan.Delta a1 a2 b1 b2 ≠ 0 := by
  have h1 : (Nat.gcd a1 a2 : ℤ) * (MobPlan.dil a1 a2 : ℤ) = a1 := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a1 a2))
  have h2 : (Nat.gcd a1 a2 : ℤ) * (MobPlan.dil a2 a1 : ℤ) = a2 := by
    rw [Nat.gcd_comm a1 a2]
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a2 a1))
  intro hz
  apply hne
  unfold MobPlan.Delta at hz
  have hmul := congrArg (fun z : ℤ => (Nat.gcd a1 a2 : ℤ) * z) hz
  simp only [mul_sub, ← mul_assoc, h1, h2, mul_zero] at hmul
  linarith

lemma affine_positive (a : ℕ) (b : ℤ) (Y1 n : ℕ)
    (ha : 1 ≤ a) (hbase : 0 ≤ (a : ℤ) * (Y1 : ℤ) + b) (hn : Y1 < n) :
    0 < (a : ℤ) * (n : ℤ) + b := by
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hn' : (Y1 : ℤ) + 1 ≤ n := by exact_mod_cast hn
  nlinarith

/-- All endpoint bookkeeping is in the original integer affine variable. -/
lemma endpoint_bounds (x y : ℝ) (Q a : ℕ) (b : ℤ)
    (ha : 1 ≤ a) (hQ : (a : ℝ) + |(b : ℝ)| + 1 ≤ (Q : ℝ))
    (hy : 2 * (Q : ℝ) ≤ y) (hxy : 2 * y ≤ x)
    (hscale : x ^ (1 / 3 : ℝ) ≤ y / 2) :
    0 ≤ (a : ℤ) * (⌊y⌋₊ : ℤ) + b ∧
    x ^ (1 / 3 : ℝ) ≤ (((a : ℤ) * (⌊y⌋₊ : ℤ) + b) : ℝ) ∧
    (((a : ℤ) * (⌊y⌋₊ : ℤ) + b) : ℝ) ≤ (Q : ℝ) * y ∧
    (((a : ℤ) * (⌊y⌋₊ : ℤ) + b) : ℝ) ≤ (Q : ℝ) * x ∧
    (a : ℤ) * (⌊2 * y⌋₊ : ℤ) + b ≤ 2 * ((a : ℤ) * (⌊y⌋₊ : ℤ) + b) + Q ∧
    2 * ((a : ℤ) * (⌊y⌋₊ : ℤ) + b) ≤ (a : ℤ) * (⌊2 * y⌋₊ : ℤ) + b + Q ∧
    (((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ)) ≤ 2 * y := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hab : -( |(b : ℝ)| ) ≤ (b : ℝ) := neg_abs_le _
  have hab' : (b : ℝ) ≤ |(b : ℝ)| := le_abs_self _
  have hQpos : (1 : ℝ) ≤ Q := by linarith [abs_nonneg (b : ℝ)]
  have hypos : 0 ≤ y := by linarith
  have hyone : 1 ≤ y := by linarith
  have hf1 := Nat.floor_le hypos
  have hf2 := Nat.floor_le (show 0 ≤ 2 * y by positivity)
  have hl1 := Nat.lt_floor_add_one y
  have hl2 := Nat.lt_floor_add_one (2 * y)
  have hfloor : (⌊y⌋₊ : ℝ) ≤ (⌊2 * y⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_mono (show y ≤ 2 * y by linarith)
  have hlow : y / 2 ≤ (a : ℝ) * (⌊y⌋₊ : ℝ) + b := by
    have hm := mul_le_mul_of_nonneg_left (show y - 1 ≤ (⌊y⌋₊ : ℝ) by linarith) (show 0 ≤ (a : ℝ) by positivity)
    have ht := mul_nonneg (show 0 ≤ (a : ℝ) - 1 by linarith) (show 0 ≤ y - 1 by linarith)
    nlinarith
  have hupp : (a : ℝ) * (⌊y⌋₊ : ℝ) + b ≤ (Q : ℝ) * y := by
    have hm := mul_le_mul_of_nonneg_left hf1 (show 0 ≤ (a : ℝ) by positivity)
    have ht := mul_nonneg (abs_nonneg (b : ℝ)) (show 0 ≤ y - 1 by linarith)
    have ht' := mul_le_mul_of_nonneg_right hQ hypos
    nlinarith
  have hcarry0 : 2 * (⌊y⌋₊ : ℝ) ≤ (⌊2 * y⌋₊ : ℝ) := by
    have hn : ((2 * ⌊y⌋₊ : ℕ) : ℝ) ≤ 2 * y := by push_cast; linarith
    exact_mod_cast (Nat.le_floor hn)
  have hcarry1 : (⌊2 * y⌋₊ : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) + 1 := by
    have hlt : ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 := by
      exact_mod_cast (show (⌊2 * y⌋₊ : ℝ) < ((2 * ⌊y⌋₊ + 2 : ℕ) : ℝ) by push_cast; linarith)
    exact_mod_cast (show ⌊2 * y⌋₊ ≤ 2 * ⌊y⌋₊ + 1 by omega)
  have hmul0 := mul_le_mul_of_nonneg_left hcarry0 (show 0 ≤ (a : ℝ) by positivity)
  have hmul1 := mul_le_mul_of_nonneg_left hcarry1 (show 0 ≤ (a : ℝ) by positivity)
  have he1 : ((a : ℤ) * (⌊y⌋₊ : ℤ) + b : ℝ) = (a : ℝ) * (⌊y⌋₊ : ℝ) + b := by push_cast; rfl
  have he2 : ((a : ℤ) * (⌊2 * y⌋₊ : ℤ) + b : ℝ) = (a : ℝ) * (⌊2 * y⌋₊ : ℝ) + b := by push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 ≤ (a : ℝ) * (⌊y⌋₊ : ℝ) + b by linarith)
  · simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hscale.trans hlow
  · simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hupp
  · have h := mul_le_mul_of_nonneg_left (show y ≤ x by linarith) (show 0 ≤ (Q : ℝ) by positivity)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hupp.trans h
  · exact_mod_cast (show (a : ℝ) * (⌊2 * y⌋₊ : ℝ) + b ≤ 2 * ((a : ℝ) * (⌊y⌋₊ : ℝ) + b) + Q by nlinarith)
  · exact_mod_cast (show 2 * ((a : ℝ) * (⌊y⌋₊ : ℝ) + b) ≤ (a : ℝ) * (⌊2 * y⌋₊ : ℝ) + b + Q by nlinarith)
  · rw [Nat.cast_sub (by exact_mod_cast hfloor)]
    linarith

end MobRootLocal1029
