import TwoPlan

namespace SignFinite1061
open Finset

lemma lam_abs (n : ℕ) : |((ArithmeticFunction.liouville n : ℤ) : ℝ)| ≤ 1 := by
  by_cases h : n = 0
  · simp [h]
  · simp [ArithmeticFunction.liouville_apply h, abs_pow]

lemma bad_card (ν : ℤ) (N : ℕ) :
    ((Icc 1 N).filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν)).card ≤ ν.natAbs := by
  calc
    _ ≤ (Icc 1 ν.natAbs).card := by
      apply card_le_card
      intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      have hν : -ν ≤ ((-ν).natAbs : ℤ) := Int.le_natAbs
      simp only [Int.natAbs_neg] at hν
      omega
    _ = _ := by simp

lemma filtered_bound (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (ν : ℤ) (N : ℕ) :
    |∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν), f n| ≤
      |∑ n ∈ Icc 1 N, f n| + ν.natAbs := by
  classical
  have hb : |∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν), f n| ≤ ν.natAbs := by
    calc
      _ ≤ ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν), |f n| := abs_sum_le_sum_abs _ _
      _ ≤ (((Icc 1 N).filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν)).card : ℝ) := by
        simpa using sum_le_sum (fun n (_ : n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν)) => hf n)
      _ ≤ _ := by exact_mod_cast bad_card ν N
  have hs := sum_filter_add_sum_filter_not (Icc 1 N) (fun n : ℕ => 0 < (n : ℤ) + ν) f
  calc
    _ = |(∑ n ∈ Icc 1 N, f n) - ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν), f n| := by
      rw [← hs]; congr 1; ring
    _ ≤ |∑ n ∈ Icc 1 N, f n| + |∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν), f n| := abs_sub _ _
    _ ≤ _ := add_le_add le_rfl hb

lemma shifted_sum (f : ℕ → ℝ) (ν : ℤ) (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν), f ((n : ℤ) + ν).toNat) =
      ∑ m ∈ (Icc 1 ((N : ℤ) + ν).toNat).filter (fun m : ℕ => 0 < (m : ℤ) + (-ν)), f m := by
  classical
  apply sum_bij (fun (n : ℕ) _ => ((n : ℤ) + ν).toNat)
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    omega
  · intro n hn m hm heq
    simp only [mem_filter, mem_Icc] at hn hm
    omega
  · intro m hm
    refine ⟨((m : ℤ) - ν).toNat, ?_, ?_⟩
    · simp only [mem_filter, mem_Icc] at hm ⊢
      omega
    · simp only [mem_filter, mem_Icc] at hm
      omega
  · intro n hn
    rfl

lemma card_error (ν : ℤ) (x : ℝ) (hx : 0 ≤ x) :
    |(((Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).card : ℝ) - x| ≤
      (ν.natAbs : ℝ) + 1 := by
  have hc := card_filter_add_card_filter_not (s := Icc 1 ⌊x⌋₊) (fun n : ℕ => 0 < (n : ℤ) + ν)
  have hb := bad_card ν ⌊x⌋₊
  have hu := card_filter_le (Icc 1 ⌊x⌋₊) (fun n : ℕ => 0 < (n : ℤ) + ν)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc hu
  have hfloor := Nat.floor_le hx
  have hfloor' := Nat.lt_floor_add_one x
  have hcr : (((Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).card : ℝ) +
      (((Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν)).card : ℝ) = ⌊x⌋₊ := by exact_mod_cast hc
  have hbr : (((Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν)).card : ℝ) ≤ ν.natAbs := by exact_mod_cast hb
  have hur : (((Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).card : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hu
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma one_le_scale {x : ℝ} (hx : 2 ≤ x) : 1 ≤ x / Real.log x := by
  have hp : 0 < Real.log x := Real.log_pos (by linarith)
  apply (le_div_iff₀ hp).mpr
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
  linarith

lemma scaled_bound {C x y : ℝ} (hC : 0 ≤ C) (hx : 4 ≤ x)
    (hxy : x/2 ≤ y) (hyx : y ≤ 2*x) : C*y/Real.log y ≤ 4*C*x/Real.log x := by
  have hx0 : 0 < x := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLy : 0 < Real.log y := Real.log_pos (by linarith)
  have hs : x ≤ y^2 := by nlinarith
  have hl := Real.log_le_log hx0 hs
  rw [Real.log_pow] at hl
  norm_num at hl
  apply (div_le_div_iff₀ hLy hLx).mpr
  calc
    C*y*Real.log x ≤ C*(2*x)*Real.log x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyx hC) hLx.le
    _ ≤ C*(2*x)*(2*Real.log y) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

lemma shifted_endpoint (ν : ℤ) {x : ℝ} (hx : 2*((ν.natAbs : ℝ)+1) ≤ x) :
    x/2 ≤ (((⌊x⌋₊ : ℤ) + ν).toNat : ℝ) ∧ (((⌊x⌋₊ : ℤ) + ν).toNat : ℝ) ≤ 2*x := by
  have hx0 : 0 ≤ x := by have := Nat.cast_nonneg (α := ℝ) ν.natAbs; linarith
  have hfloor := Nat.floor_le hx0
  have hfloor' := Nat.lt_floor_add_one x
  have hνlo : -(ν.natAbs : ℝ) ≤ (ν : ℝ) := by
    have h : -ν ≤ ((-ν).natAbs : ℤ) := Int.le_natAbs
    simp only [Int.natAbs_neg] at h
    have hh : -(ν.natAbs : ℤ) ≤ ν := by omega
    exact_mod_cast hh
  have hνhi : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by
    have h : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
    simpa only [Int.cast_natCast] using
      (Int.cast_le.mpr h : (ν : ℝ) ≤ ((ν.natAbs : ℤ) : ℝ))
  have hposR : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) + (ν : ℝ) := by linarith
  have hposZ : (0 : ℤ) ≤ (⌊x⌋₊ : ℤ) + ν := by exact_mod_cast hposR
  have he : (((⌊x⌋₊ : ℤ) + ν).toNat : ℝ) = (⌊x⌋₊ : ℝ) + (ν : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hposZ
  rw [he]
  constructor <;> linarith

end SignFinite1061
