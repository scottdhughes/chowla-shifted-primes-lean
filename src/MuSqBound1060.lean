import MuSqFinite1060

namespace MuSqBound1060
open Finset MuSqFinite1060
local notation "μ" => fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℝ)

lemma divisor_bound (hd : TwoPlan.MuSqDiv) (ν : ℤ) (N D : ℕ)
    (x L C : ℝ) (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hAP : ∀ d c : ℕ, 1 ≤ d →
      |∑ n ∈ (Icc 1 N).filter (fun n : ℕ => n ≡ c [MOD d^2]), μ n| ≤
        C * (d : ℝ)^6 * x / L^8) :
    |∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
      μ n * (μ ((n : ℤ) + ν).toNat)^2| ≤
      (D : ℝ) * (C * (D : ℝ)^6 * x / L^8 + ν.natAbs) +
        2 * ((N + ν.natAbs : ℕ) : ℝ) / ((D : ℝ) + 1) := by
  classical
  let M := N + ν.natAbs
  let f := fun d : ℕ => μ d *
    ∑ n ∈ ((Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).filter
      (fun n : ℕ => d^2 ∣ ((n : ℤ) + ν).toNat), μ n
  have hhead (d : ℕ) (hd1 : 1 ≤ d) (hdD : d ≤ D) :
      |f d| ≤ C * (D : ℝ)^6 * x / L^8 + ν.natAbs := by
    have hq : 1 ≤ d^2 := by nlinarith
    have ha := (prefix_boundary ν N (d^2) hq).trans
      (add_le_add (hAP d ((-ν) % ((d^2 : ℕ) : ℤ)).toNat hd1) le_rfl)
    have hb : C * (d : ℝ)^6 * x / L^8 ≤ C * (D : ℝ)^6 * x / L^8 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hx
      apply mul_le_mul_of_nonneg_left _ hC
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdD) 6
    calc
      |f d| = |μ d| * |∑ n ∈ ((Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).filter
        (fun n : ℕ => d^2 ∣ ((n : ℤ) + ν).toNat), μ n| := abs_mul _ _
      _ ≤ 1 * |∑ n ∈ ((Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).filter
        (fun n : ℕ => d^2 ∣ ((n : ℤ) + ν).toNat), μ n| :=
        mul_le_mul_of_nonneg_right (mu_abs d) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact ha.trans (add_le_add hb le_rfl)
  have hhs : ∑ d ∈ (Icc 1 M).filter (fun d : ℕ => d ≤ D), |f d| ≤
      (D : ℝ) * (C * (D : ℝ)^6 * x / L^8 + ν.natAbs) := by
    calc
      _ ≤ ∑ d ∈ (Icc 1 M).filter (fun d : ℕ => d ≤ D),
          (C * (D : ℝ)^6 * x / L^8 + ν.natAbs) := by
        apply sum_le_sum
        intro d hd
        exact hhead d (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2
      _ ≤ ∑ d ∈ Icc 1 D, (C * (D : ℝ)^6 * x / L^8 + ν.natAbs) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩
        · intro d hd hnot
          positivity
      _ = _ := by simp <;> ring
  have hts : ∑ d ∈ (Icc 1 M).filter (fun d : ℕ => ¬ d ≤ D), |f d| ≤
      2 * (M : ℝ) / ((D : ℝ)+1) := by
    calc
      _ ≤ ∑ d ∈ (Icc 1 M).filter (fun d : ℕ => ¬ d ≤ D),
          (M : ℝ) * ((d : ℝ)^2)⁻¹ := by
        apply sum_le_sum
        intro d hd
        simpa only [f, M, div_eq_mul_inv] using tail_inner ν N d
      _ = (M : ℝ) * ∑ d ∈ (Icc 1 M).filter (fun d : ℕ => ¬ d ≤ D), ((d : ℝ)^2)⁻¹ := by rw [mul_sum]
      _ ≤ (M : ℝ) * ∑ d ∈ Ioo D (M+1), ((d : ℝ)^2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          simp only [mem_filter, mem_Icc, mem_Ioo] at hd ⊢
          omega
        · intro d hd hnot
          positivity
      _ ≤ (M : ℝ) * (2 / ((D : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le (α := ℝ) D (M+1)) (by positivity)
      _ = _ := by ring
  rw [expand_left hd]
  change |∑ d ∈ Icc 1 M, f d| ≤ _
  calc
    _ ≤ ∑ d ∈ Icc 1 M, |f d| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ d ∈ (Icc 1 M).filter (fun d : ℕ => d ≤ D), |f d|) +
        ∑ d ∈ (Icc 1 M).filter (fun d : ℕ => ¬ d ≤ D), |f d| :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := add_le_add hhs hts

lemma log_sq_bound {x : ℝ} (hx : 1 ≤ x) : (Real.log x)^2 ≤ 4*x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hh := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx0.le] at hh
  have hsq := Real.sq_sqrt hx0.le
  have hle : Real.log x ≤ 2 * Real.sqrt x := by linarith
  have hp := pow_le_pow_left₀ hl hle 2
  nlinarith

lemma one_sided (hd : TwoPlan.MuSqDiv) (hc : TwoPlan.MuSqClassBody) (ν : ℤ) :
    ∃ C x0 : ℝ, 0 ≤ C ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        μ n * (μ ((n : ℤ) + ν).toNat)^2| ≤ C * x / Real.log x := by
  obtain ⟨K, hK⟩ := hc 8 (by norm_num)
  let C := max K 0
  have hC : 0 ≤ C := le_max_right _ _
  have hKC : K ≤ C := le_max_left _ _
  refine ⟨128*C + 8*ν.natAbs + 4, max (Real.exp 2) (ν.natAbs : ℝ), by positivity, ?_, ?_⟩
  · have he := Real.add_one_le_exp (2 : ℝ)
    exact (by linarith : (2 : ℝ) ≤ Real.exp 2).trans (le_max_left _ _)
  intro x hx
  have he : Real.exp 2 ≤ x := (le_max_left _ _).trans hx
  have hν : (ν.natAbs : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx2 : 2 ≤ x := by have := Real.add_one_le_exp (2 : ℝ); linarith
  have hx0 : 0 < x := by linarith
  have hL : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr he
  have hL0 : 0 < Real.log x := by linarith
  let D := ⌊Real.log x⌋₊ + 1
  have hDlo : Real.log x ≤ (D : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.log x)
    simpa only [D, Nat.cast_add, Nat.cast_one] using h.le
  have hDhi : (D : ℝ) ≤ 2 * Real.log x := by
    have h := Nat.floor_le hL0.le
    dsimp [D]
    push_cast
    linarith
  have hAP : ∀ d c : ℕ, 1 ≤ d →
      |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n ≡ c [MOD d^2]), μ n| ≤
        C * (d : ℝ)^6 * x / (Real.log x)^8 := by
    intro d c hd
    have h := hK d c hd x hx2
    have hr : Real.log x ^ (-(8 : ℝ)) = ((Real.log x)^8)⁻¹ := by
      rw [Real.rpow_neg hL0.le]
      norm_num
    rw [hr] at h
    apply h.trans
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKC (by positivity)) hx0.le) (by positivity)
  have hmain := divisor_bound hd ν ⌊x⌋₊ D x (Real.log x) C hx0.le hC hAP
  have hDpow : (D : ℝ)^7 ≤ 128*(Real.log x)^7 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ D) hDhi 7
    norm_num [mul_pow] at h ⊢
    exact h
  have hhead : (D : ℝ) * (C * (D : ℝ)^6 * x / (Real.log x)^8) ≤
      128*C*x / Real.log x := by
    calc
      _ = C*x*(D : ℝ)^7 / (Real.log x)^8 := by ring
      _ ≤ C*x*(128*(Real.log x)^7) / (Real.log x)^8 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDpow (by positivity)) (by positivity)
      _ = _ := by field_simp
  have hbd : (D : ℝ)*(ν.natAbs : ℝ) ≤ 8*(ν.natAbs : ℝ)*x / Real.log x := by
    apply (le_div_iff₀ hL0).mpr
    have hsq := log_sq_bound (by linarith : 1 ≤ x)
    have h := mul_le_mul_of_nonneg_right hDhi (by positivity : 0 ≤ (ν.natAbs : ℝ) * Real.log x)
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (ν.natAbs : ℝ))]
  have htail : 2 * ((⌊x⌋₊ + ν.natAbs : ℕ) : ℝ) / ((D : ℝ)+1) ≤ 4*x / Real.log x := by
    have hfloor := Nat.floor_le hx0.le
    have hnum : 2 * ((⌊x⌋₊ + ν.natAbs : ℕ) : ℝ) ≤ 4*x := by push_cast; linarith
    calc
      _ ≤ (4*x) / ((D : ℝ)+1) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hL0 (by linarith)
  apply hmain.trans
  rw [mul_add]
  calc
    _ ≤ 128*C*x / Real.log x + 8*(ν.natAbs : ℝ)*x / Real.log x + 4*x / Real.log x :=
      add_le_add (add_le_add hhead hbd) htail
    _ = _ := by ring

end MuSqBound1060
