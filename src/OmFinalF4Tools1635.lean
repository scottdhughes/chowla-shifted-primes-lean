import OmFinalPlan
import MobPlan

open Finset Filter

namespace OmFinalF4Tools1635

theorem vw_nonneg (w : ℝ) (N : ℕ) : 0 ≤ SqModel.vw 2 w N := by
  unfold SqModel.vw
  apply mul_nonneg
  · unfold Rough.cZ
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    apply div_nonneg <;> linarith
  · apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
    have hi : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    linarith

/-- An absolute finite comparison; no Mertens input is required. -/
theorem exp_density (P : Finset ℕ) (hP : ∀ q ∈ P, 2 < q) :
    -(∑ q ∈ P, (1 : ℝ) / (q : ℝ)) ≤
      4 + Real.log (∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ))) := by
  classical
  have hpos (q : ℕ) (hq : q ∈ P) : 0 < 1 - (1 : ℝ) / q := by
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hP q hq
    have : (1 : ℝ) / q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  rw [Real.log_prod (fun q hq => (hpos q hq).ne')]
  have ht (q : ℕ) (hq : q ∈ P) :
      -(1 : ℝ) / q ≤ Real.log (1 - (1 : ℝ) / q) + 2 * ((q : ℝ) ^ 2)⁻¹ := by
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hP q hq
    have ht0 : 0 ≤ (1 : ℝ) / q := by positivity
    have ht2 : (1 : ℝ) / q ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < q) (by norm_num)]
      linarith
    have hh := Real.abs_log_sub_add_sum_range_le
      (show |(1 : ℝ) / q| < 1 by rw [abs_of_nonneg ht0]; linarith) 1
    norm_num only [sum_range_succ, sum_range_zero, zero_add, pow_one, Nat.cast_zero,
      zero_add, div_one, abs_of_nonneg ht0] at hh
    have hb : ((1 : ℝ) / q) ^ 2 / (1 - 1 / q) ≤ 2 * ((1 : ℝ) / q) ^ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - (1 : ℝ) / q)]
      nlinarith [mul_nonneg (sq_nonneg ((1 : ℝ) / q)) (show 0 ≤ 1 - 2 * (1 / (q : ℝ)) by linarith)]
    have he : ((1 : ℝ) / q) ^ 2 = ((q : ℝ) ^ 2)⁻¹ := by ring
    rw [he] at hb
    rw [he] at hh
    rw [neg_div]
    linarith [(abs_le.mp hh).1]
  have hs : ∑ q ∈ P, ((q : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have hsub : P ⊆ Ioo 0 (P.sup id + 1) := by
      intro q hq
      have := hP q hq
      have hsup : q ≤ P.sup id := le_sup (f := id) hq
      simp only [mem_Ioo]
      exact ⟨by omega, by omega⟩
    have h := sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => (by positivity : 0 ≤ ((q : ℝ) ^ 2)⁻¹))
    exact h.trans (by simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (P.sup id + 1)))
  have h := sum_le_sum ht
  simp only [sum_add_distrib, ← mul_sum, neg_div, sum_neg_distrib] at h
  linarith

/-- A union bound with nonnegative weights, including the empty family. -/
theorem cover_sum {ι : Type*} [DecidableEq ι] (I : Finset ℕ) (T : Finset ι)
    (p : ℕ → Prop) (q : ι → ℕ → Prop) [DecidablePred p]
    [∀ t, DecidablePred (q t)] (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hcov : ∀ n ∈ I, p n → ∃ t ∈ T, q t n) :
    ∑ n ∈ I, (if p n then f n else 0) ≤
      ∑ t ∈ T, ∑ n ∈ I, (if q t n then f n else 0) := by
  rw [sum_comm]
  apply sum_le_sum
  intro n hn
  by_cases hp : p n
  · obtain ⟨t, ht, hq⟩ := hcov n hn hp
    rw [if_pos hp]
    have h := single_le_sum (s := T) (f := fun t => if q t n then f n else 0)
      (fun t _ => by split_ifs <;> first | exact hf n | exact le_refl _) ht
    simpa only [if_pos hq] using h
  · rw [if_neg hp]
    exact sum_nonneg (fun t _ => by split_ifs <;> first | exact hf n | exact le_refl _)


theorem coefficient_le (r f : ℝ) (k e : ℕ) (hr : 0 < r) (hf : 0 ≤ f) :
    (if e = k then f else 0) ≤ (r ^ k)⁻¹ * (f * r ^ e) := by
  split_ifs with he
  · rw [he]
    have hp : r ^ k ≠ 0 := (pow_pos hr k).ne'
    exact le_of_eq (by field_simp)
  · positivity

theorem shifted_model (y : ℝ) (hy : 2 ≤ y) (P : Finset ℕ)
    (F : ℕ → ℝ) (hF : ∀ N, 0 ≤ F N) :
    ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
      (if ∀ q ∈ P, ¬ q ∣ n + 2 then F (n + 2) else 0) ≤
    ∑ N ∈ (Ioc ⌊y⌋₊ ⌊3 * y⌋₊).filter
      (fun N : ℕ => Odd N ∧ ∀ q ∈ P, ¬ q ∣ N), F N := by
  classical
  let S := ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n)).filter
    (fun n => ∀ q ∈ P, ¬ q ∣ n + 2)
  have he : (∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
      (if ∀ q ∈ P, ¬ q ∣ n + 2 then F (n + 2) else 0)) =
      ∑ N ∈ S.image (fun n => n + 2), F N := by
    rw [sum_image]
    · exact (sum_filter _ _).symm
    · intro m _ n _ h
      change m + 2 = n + 2 at h
      omega
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg
  · intro N hN
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hN
    obtain ⟨hnS, hno⟩ := mem_filter.mp hn
    obtain ⟨hnI, hnOdd⟩ := mem_filter.mp hnS
    have hnrange := mem_Ioc.mp hnI
    have hn2 : (n : ℝ) ≤ 2 * y := (Nat.le_floor_iff (by linarith)).mp hnrange.2
    have hn3 : ((n + 2 : ℕ) : ℝ) ≤ 3 * y := by push_cast; linarith
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by omega, Nat.le_floor hn3⟩, ?_⟩
    exact ⟨hnOdd.add_even (by decide : Even 2), hno⟩
  · intro N _ _
    exact hF N


theorem romega_coefficients (hR : OmFinal.RomegaBody) :
    ∃ K Y0 : ℝ, 0 ≤ K ∧ ∀ y : ℝ, Y0 ≤ y → 2 ≤ y →
      ∀ r w : ℝ, 0 < r → r ≤ 3 / 2 → 3 ≤ w → w ≤ y →
      ∀ P : Finset ℕ, (∀ q ∈ P, q.Prime ∧ 2 < q ∧ (q : ℝ) ≤ y) →
      ∀ k : ℕ,
        (∑ n ∈ Ioc ⌊y⌋₊ ⌊2*y⌋₊,
          if (∀ q ∈ P, ¬ q ∣ n+2) ∧ ArithmeticFunction.cardFactors (n+2) = k
          then ArithmeticFunction.vonMangoldt n else 0) ≤
            (r^k)⁻¹ * (K*y*Real.log y^(r-1)*Real.exp (-(r*∑ q ∈ P, (1:ℝ)/q))) ∧
        (∑ n ∈ (Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter (fun n : ℕ => Odd n),
          if (∀ q ∈ P, ¬ q ∣ n+2) ∧ ArithmeticFunction.cardFactors (n+2) = k
          then SqModel.vw 2 w (n+2) else 0) ≤
            (r^k)⁻¹ * (K*y*Real.log y^(r-1)*Real.exp (-(r*∑ q ∈ P, (1:ℝ)/q))) := by
  classical
  obtain ⟨K, Y0, hK⟩ := hR
  refine ⟨max K 0, Y0, le_max_right _ _, ?_⟩
  intro y hy hy2 r w hr hr3 hw3 hwy P hP k
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have h := hK y hy r w hr hr3 hw3 hwy P hP
  have hK' : K*y*Real.log y^(r-1)*Real.exp (-(r*∑ q ∈ P, (1:ℝ)/q)) ≤
      max K 0*y*Real.log y^(r-1)*Real.exp (-(r*∑ q ∈ P, (1:ℝ)/q)) := by
    gcongr
    exact le_max_left _ _
  have hS1 : 0 ≤ ∑ n ∈ Ioc ⌊y⌋₊ ⌊2*y⌋₊,
      if ∀ q ∈ P, ¬q ∣ n+2 then ArithmeticFunction.vonMangoldt n * r^ArithmeticFunction.cardFactors (n+2) else 0 := by
    apply sum_nonneg
    intro n _
    split_ifs
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (pow_pos hr _).le
    · rfl
  have hS2 : 0 ≤ ∑ N ∈ (Ioc ⌊y⌋₊ ⌊3*y⌋₊).filter
      (fun N : ℕ => Odd N ∧ ∀ q ∈ P, ¬ q ∣ N),
      SqModel.vw 2 w N * r^ArithmeticFunction.cardFactors N :=
    sum_nonneg (fun N _ => mul_nonneg (vw_nonneg w N) (pow_pos hr _).le)
  have h1 := (le_add_of_nonneg_right hS2).trans (h.trans hK')
  have h2 := (le_add_of_nonneg_left hS1).trans (h.trans hK')
  constructor
  · calc _ ≤ (r^k)⁻¹ * (∑ n ∈ Ioc ⌊y⌋₊ ⌊2*y⌋₊,
        if ∀ q ∈ P, ¬q ∣ n+2 then ArithmeticFunction.vonMangoldt n * r^ArithmeticFunction.cardFactors (n+2) else 0) := by
          rw [mul_sum]
          apply sum_le_sum
          intro n _
          by_cases hn : ∀ q ∈ P, ¬q ∣ n+2
          · simp only [if_pos hn, and_iff_right hn]
            exact coefficient_le r (ArithmeticFunction.vonMangoldt n) k
              (ArithmeticFunction.cardFactors (n+2)) hr ArithmeticFunction.vonMangoldt_nonneg
          · simp only [hn, false_and, ite_false, mul_zero, le_refl]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · have hshift := shifted_model y hy2 P
        (fun N => SqModel.vw 2 w N * r^ArithmeticFunction.cardFactors N)
        (fun N => mul_nonneg (vw_nonneg w N) (pow_pos hr _).le)
    calc _ ≤ (r^k)⁻¹ * (∑ n ∈ (Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter (fun n : ℕ => Odd n),
        if ∀ q ∈ P, ¬q ∣ n+2 then SqModel.vw 2 w (n+2) * r^ArithmeticFunction.cardFactors (n+2) else 0) := by
          rw [mul_sum]
          apply sum_le_sum
          intro n _
          by_cases hn : ∀ q ∈ P, ¬q ∣ n+2
          · simp only [if_pos hn, and_iff_right hn]
            exact coefficient_le r (SqModel.vw 2 w (n+2)) k
              (ArithmeticFunction.cardFactors (n+2)) hr (vw_nonneg w (n+2))
          · simp only [hn, false_and, ite_false, mul_zero, le_refl]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hshift.trans h2) (by positivity)


end OmFinalF4Tools1635
