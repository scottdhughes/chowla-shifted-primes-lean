import JointBand1145
import JointError1129

noncomputable section
open Finset
open scoped BigOperators
namespace JointLevels1145
open JointFinite1145 JointBand1145

theorem dyadic_logs (x y : ℝ) (hx : 1 < x) (hL : 48 ≤ Real.log x)
    (hy : x^(1/2 : ℝ)/2 ≤ y) (hyx : y ≤ x) :
    4 ≤ y ∧ Real.log x/3 ≤ Real.log y ∧ Real.log y ≤ Real.log x ∧
      Real.log (2*y) ≤ 2*Real.log x ∧ y^(1/10 : ℝ) ≤ (⌊y⌋₊ : ℝ) ∧
      ((⌊2*y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) ≤ 2*y := by
  have hxpos : 0 < x := by linarith
  have hsqrt : x^(1/2 : ℝ) = Real.exp (Real.log x/2) := by
    rw [Real.rpow_def_of_pos hxpos]
    congr 1
    ring
  have hy4 : 4 ≤ y := by
    have h := Real.add_one_le_exp (Real.log x/2)
    rw [hsqrt] at hy
    linarith
  have hypos : 0 < y := by linarith
  have hl2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hty : Real.log x/3 ≤ Real.log y := by
    have hh := Real.log_le_log (by positivity : 0 < Real.exp (Real.log x/2)/2)
      (show Real.exp (Real.log x/2)/2 ≤ y by simpa only [hsqrt] using hy)
    rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hh
    linarith
  have htx := Real.log_le_log hypos hyx
  have hlogU : Real.log (2*y) ≤ 2*Real.log x := by
    rw [Real.log_mul (by norm_num) hypos.ne']
    linarith
  have hzfloor : y^(1/10 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
    have hpow : y^(1/10 : ℝ) ≤ y^(1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y) (by norm_num)
    have hs : Real.sqrt y ≤ y/2 := by
      have hsq := Real.sq_sqrt hypos.le
      have hn := Real.sqrt_nonneg y
      have hh := mul_nonneg hypos.le (sub_nonneg.mpr hy4)
      nlinarith
    have hfl := Nat.lt_floor_add_one y
    have hf : y/2 ≤ (⌊y⌋₊ : ℝ) := by linarith
    have hs' : y^(1/2 : ℝ) ≤ y/2 := by simpa only [Real.sqrt_eq_rpow] using hs
    exact hpow.trans (hs'.trans hf)
  have hlen : ((⌊2*y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) ≤ 2*y :=
    (show ((⌊2*y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) ≤ ⌊2*y⌋₊ by exact_mod_cast Nat.sub_le ⌊2*y⌋₊ ⌊y⌋₊).trans
      (Nat.floor_le (by positivity))
  exact ⟨hy4, hty, htx, hlogU, hzfloor, hlen⟩

theorem level_data (L y : ℝ) (hL : 48 ≤ L) (hy : 0 < y)
    (htlo : L/3 ≤ Real.log y) (hthi : Real.log y ≤ L)
    (hlog : 10 * Real.log L ≤ L/12) :
    1 ≤ y/L^10 ∧ 0 ≤ Real.log (y/L^10) ∧ Real.log (y/L^10) ≤ L := by
  have hLp : 0 < L := by linarith
  have hDpos : 0 < y/L^10 := by positivity
  have hlogD : Real.log (y/L^10) = Real.log y - 10*Real.log L := by
    rw [Real.log_div hy.ne' (by positivity : L^10 ≠ 0), Real.log_pow]
    norm_num
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hDlog : 0 ≤ Real.log (y/L^10) := by rw [hlogD]; linarith
  exact ⟨(Real.log_nonneg_iff hDpos).mp hDlog, hDlog, by rw [hlogD]; linarith⟩

theorem level_model (L y C A H θ : ℝ) (hL : 48 ≤ L) (hy : 0 < y)
    (htlo : L/3 ≤ Real.log y) (hlog : 10 * Real.log L ≤ L/12)
    (hm : 4 * (L^(1/2 : ℝ) + L^θ + 2*C) ≤ L/12)
    (hA : A ≤ L^(1/2 : ℝ) + C) (hH : H ≤ L^θ + C) :
    4*(A+H) ≤ Real.log (y/L^10) := by
  have hLp : 0 < L := by linarith
  rw [Real.log_div hy.ne' (by positivity : L^10 ≠ 0), Real.log_pow]
  norm_num
  linarith

theorem level_prime (L y C A H θ : ℝ) (hL : 48 ≤ L) (hy : 0 < y)
    (htlo : L/3 ≤ Real.log y) (hlog : 10 * Real.log L ≤ L/12)
    (hm : 4 * (L^(1/2 : ℝ) + L^θ + 2*C) ≤ L/12)
    (hA : A ≤ Real.log y/10 + C) (hH : H ≤ L^θ + C) :
    4*(A+H) ≤ Real.log (y/L^10) := by
  have hLp : 0 < L := by linarith
  have hs : 0 ≤ L^(1/2 : ℝ) := Real.rpow_nonneg hLp.le _
  rw [Real.log_div hy.ne' (by positivity : L^10 ≠ 0), Real.log_pow]
  norm_num
  linarith

theorem weighted_error (L y K weight : ℝ) (hL : 1 ≤ L) (hy : 0 ≤ y)
    (hK : 0 ≤ K) (hw0 : 0 ≤ weight) (hw : weight ≤ K*L)
    (hlog0 : 0 ≤ Real.log (y/L^10)) (hlog : Real.log (y/L^10) ≤ L) :
    weight * (y/L^10) * (1 + Real.log (y/L^10))^6 ≤ 64*K*y/L := by
  have hLp : 0 < L := by linarith
  calc
    _ ≤ (K*L) * (y/L^10) * (2*L)^6 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hw (by positivity)
      · exact pow_le_pow_left₀ (by linarith) (by linarith) 6
      · positivity
      · positivity
    _ = 64*K*y/L^3 := JointError1129.error_identity L y K hLp.ne'
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) hLp
      have hsq : 1 ≤ L^2 := one_le_pow₀ hL
      have hmul := mul_le_mul_of_nonneg_left hsq hLp.le
      nlinarith

end JointLevels1145
