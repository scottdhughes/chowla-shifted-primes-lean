import OmFinalPlan
import CramerPlan
import Pre1630Plan

open Finset Filter

namespace OmFinalF5Tools1635

theorem delta_bounds (a : ℝ) (ha : 0 < a) :
    0 < OmFinalPlan.dl a ∧ OmFinalPlan.dl a ≤ 1/10 := by
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  unfold OmFinalPlan.dl
  constructor
  · apply div_pos
    · apply lt_min
      · exact mul_pos ha (Real.log_pos (by norm_num))
      · linarith
    · norm_num
  · have h := min_le_right (a*Real.log 2) (9/4-3*Real.log 2)
    linarith

theorem q_delta (a α : ℝ) (ha : 0 < a) (hα : 0 < α) (hα3 : α ≤ 3) :
    OmFinalPlan.Qf α + 2*OmFinalPlan.dl a ≤ 3 := by
  have hlog : Real.log α ≤ 3/2 := by
    have h := Real.log_le_log hα hα3
    linarith [Real.log_three_lt_d9]
  have h := mul_le_mul_of_nonneg_left hlog hα.le
  have hd := (delta_bounds a ha).2
  unfold OmFinalPlan.Qf
  nlinarith

/-- Coefficient extraction with the precise odd-model normalization of CombBody. -/
theorem marked_coefficient (h3 : OmFinalPlan.F3) (I : Finset ℕ)
    (marked : ℕ → Prop) [DecidablePred marked] (f g : ℕ → ℝ) (e : ℕ → ℕ)
    (k : ℕ) (B : ℝ)
    (hpol : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(∑ n ∈ I, if marked n then (f n : ℂ)*z^e n else 0) -
        ∑ n ∈ I.filter (fun n : ℕ => Odd n),
          if marked n then z^e n*(g n : ℂ) else 0‖ ≤ B) :
    |(∑ n ∈ I, if marked n ∧ e n = k then f n else 0) -
      ∑ n ∈ I.filter (fun n : ℕ => Odd n),
        if marked n ∧ e n = k then g n else 0| ≤ B := by
  classical
  let A : ℕ → ℂ := fun n => (if marked n then (f n : ℂ) else 0) -
    (if Odd n ∧ marked n then (g n : ℂ) else 0)
  have hall : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ I, A n*z^e n‖ ≤ B := by
    intro z hz
    have hid : (∑ n ∈ I, A n*z^e n) =
      (∑ n ∈ I, if marked n then (f n : ℂ)*z^e n else 0) -
        ∑ n ∈ I.filter (fun n : ℕ => Odd n),
          if marked n then z^e n*(g n : ℂ) else 0 := by
      rw [sum_filter, ← sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      by_cases hm : marked n <;> by_cases ho : Odd n <;>
        simp [A, hm, ho] <;> ring
    rw [hid]
    exact hpol z hz
  have hc := h3 I A e B k hall
  have hid : (∑ n ∈ I.filter (fun n => e n = k), A n) =
      (((∑ n ∈ I, if marked n ∧ e n = k then f n else 0) -
        ∑ n ∈ I.filter (fun n : ℕ => Odd n),
          if marked n ∧ e n = k then g n else 0 : ℝ) : ℂ) := by
    push_cast
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hm : marked n <;> by_cases ho : Odd n <;> by_cases he : e n = k <;>
      simp [A, hm, ho, he]
  rw [hid, Complex.norm_real, Real.norm_eq_abs] at hc
  exact hc

theorem range_difference (I : Finset ℕ) (v : ℕ → ℕ) (K0 k : ℕ)
    (f g : ℕ → ℝ) (e : ℕ → ℕ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (M U : ℝ)
    (hM : |(∑ n ∈ I, if K0 ≤ v n ∧ e n = k then f n else 0) -
      ∑ n ∈ I.filter (fun n : ℕ => Odd n),
        if K0 ≤ v n ∧ e n = k then g n else 0| ≤ M)
    (hU1 : (∑ n ∈ I, if v n < K0 ∧ e n = k then f n else 0) ≤ U)
    (hU2 : (∑ n ∈ I.filter (fun n : ℕ => Odd n),
      if v n < K0 ∧ e n = k then g n else 0) ≤ U) :
    |(∑ n ∈ I, if e n = k then f n else 0) -
      ∑ n ∈ I.filter (fun n : ℕ => Odd n), if e n = k then g n else 0| ≤ M+2*U := by
  classical
  have split_sum (S : Finset ℕ) (h : ℕ → ℝ) :
      (∑ n ∈ S, if e n = k then h n else 0) =
        (∑ n ∈ S, if K0 ≤ v n ∧ e n = k then h n else 0) +
          ∑ n ∈ S, if v n < K0 ∧ e n = k then h n else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hv : K0 ≤ v n <;> by_cases he : e n = k <;> simp [hv, he, not_lt.mpr, lt_of_not_ge]
  rw [split_sum I f, split_sum (I.filter (fun n : ℕ => Odd n)) g]
  have hU10 : 0 ≤ ∑ n ∈ I, if v n < K0 ∧ e n = k then f n else 0 := by
    apply sum_nonneg; intro n _; split_ifs <;> first | exact hf n | rfl
  have hU20 : 0 ≤ ∑ n ∈ I.filter (fun n : ℕ => Odd n),
      if v n < K0 ∧ e n = k then g n else 0 := by
    apply sum_nonneg; intro n _; split_ifs <;> first | exact hg n | rfl
  apply abs_le.mpr
  obtain ⟨hm1, hm2⟩ := abs_le.mp hM
  constructor <;> linarith

theorem dyadic_sum_le (x : ℝ) (hx : 0 ≤ x) (J : ℕ) :
    ∑ j ∈ Icc 1 J, x / (2 : ℝ)^j ≤ x := by
  have hid : ∑ j ∈ Icc 1 J, x/(2:ℝ)^j = x*(1-(2:ℝ)⁻¹^J) := by
    rw [show Icc 1 J = Ico 1 (J+1) by ext n; simp,
      sum_Ico_eq_sum_range]
    have he (j : ℕ) : x/(2:ℝ)^(1+j) = (x/2)*((2:ℝ)⁻¹)^j := by
      rw [pow_add, pow_one, inv_pow]
      field_simp
    simp_rw [he]
    rw [← mul_sum, geom_sum_eq (by norm_num : (2:ℝ)⁻¹ ≠ 1)]
    rw [show J+1-1 = J by omega]
    ring
  rw [hid]
  nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹) J]


end OmFinalF5Tools1635
