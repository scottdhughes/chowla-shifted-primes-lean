import WeightedPlan
import T3Moments1099

namespace WProof1248
open Finset

/-- The cutoff depends on y, while only its logarithm is compared with log x. -/
lemma affine_moment (hm : Trunc.DCMoment) (C a : ℕ) (b : ℤ)
    (hC : 1 ≤ C) (ha : 1 ≤ a) (x y : ℝ) (hy : 1 ≤ y) (hyx : y ≤ x)
    (hL : 1 ≤ Real.log x)
    (hb : 0 ≤ (a : ℤ) * (⌊y⌋₊ : ℤ) + b) :
    ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, (TypeI.tau C (((a : ℤ) * (n : ℤ) + b).toNat) : ℝ)^2 ≤
      ((2 * (a : ℝ) + |(b : ℝ)| + 1) *
        (2 + Real.log (2 * (a : ℝ) + |(b : ℝ)| + 1))^(C^2-1)) *
        y * (Real.log x)^(C^2-1) := by
  let D : ℝ := 2 * (a : ℝ) + |(b : ℝ)| + 1
  let H : ℕ := ⌊D * y⌋₊
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hD : 1 ≤ D := by dsimp [D]; linarith [abs_nonneg (b : ℝ)]
  have hD0 : 0 < D := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hx0 : 0 < x := by linarith
  have hH1 : 1 ≤ H := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ D*y)).mpr
    exact_mod_cast (show (1:ℝ) ≤ D*y by nlinarith)
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hH1)
  have hHle : (H : ℝ) ≤ D*y := Nat.floor_le (by positivity)
  have harg : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2*y⌋₊, ((a : ℤ) * (n : ℤ) + b).toNat ≤ H := by
    intro n hn
    obtain ⟨hnl, hnu⟩ := mem_Ioc.mp hn
    have hnn : (⌊y⌋₊ : ℤ) ≤ n := by exact_mod_cast hnl.le
    have hab : 0 ≤ (a : ℤ) * (n : ℤ) + b := by nlinarith [Int.natCast_nonneg a]
    have hnreal : (n : ℝ) ≤ 2*y :=
      (by exact_mod_cast hnu : (n : ℝ) ≤ (⌊2*y⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hnat : (((a : ℤ) * (n : ℤ) + b).toNat : ℝ) = (a : ℝ)*n + b := by
      exact_mod_cast Int.toNat_of_nonneg hab
    apply (Nat.le_floor_iff (by positivity : 0 ≤ D*y)).mpr
    rw [hnat]
    have hba := le_abs_self (b : ℝ)
    have hbm := mul_le_mul_of_nonneg_left hy (abs_nonneg (b : ℝ))
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left hnreal ha0]
  have htransport := CofT3Moments1099.affine_transport
    (Ioc ⌊y⌋₊ ⌊2*y⌋₊) a b H ha
    (fun m => (TypeI.tau C m : ℝ)^2) (by simp [TypeI.tau]) (fun m => sq_nonneg _) harg
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlogH : 1 + Real.log H ≤ (2 + Real.log D) * Real.log x := by
    have hl := Real.log_le_log hH0 (hHle.trans (mul_le_mul_of_nonneg_left hyx hD0.le))
    rw [Real.log_mul hD0.ne' hx0.ne'] at hl
    nlinarith [mul_le_mul_of_nonneg_left hL hlogD]
  have hlogH0 : 0 ≤ 1 + Real.log H := by
    have : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
    linarith
  calc
    _ ≤ ∑ m ∈ Icc 1 H, (TypeI.tau C m : ℝ)^2 := htransport
    _ ≤ (H : ℝ) * (1 + Real.log H)^(C^2-1) := hm C H hC
    _ ≤ (D*y) * ((2 + Real.log D)*Real.log x)^(C^2-1) := by
      exact mul_le_mul hHle (pow_le_pow_left₀ hlogH0 hlogH _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; dsimp [D]; ring

end WProof1248
