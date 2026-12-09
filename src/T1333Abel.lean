import TitchPlan
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory Set Finset
open scoped Topology

namespace T1333

noncomputable def psum (f : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 ⌊t⌋₊, f a

lemma psum_measurable (f : ℕ → ℂ) : Measurable (psum f) :=
  (measurable_from_nat (f := fun m : ℕ => ∑ a ∈ Finset.Icc 1 m, f a)).comp Nat.measurable_floor

lemma zero_ext_sum (f : ℕ → ℂ) (M : ℕ) :
    ∑ a ∈ Finset.Icc 0 M, (if a = 0 then 0 else f a) = ∑ a ∈ Finset.Icc 1 M, f a := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le M), sum_cons]
  simp only [ite_true, zero_add]
  rw [← Finset.Icc_add_one_left_eq_Ioc]
  exact sum_congr rfl fun a ha => if_neg (by have := (mem_Icc.mp ha).1; omega)

lemma inv_deriv (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => (x : ℂ)⁻¹) (-1 / (t : ℂ) ^ 2) t := by
  simpa [div_eq_mul_inv] using! (hasDerivAt_inv ht).ofReal_comp

lemma abel (f : ℕ → ℂ) (U : ℝ) (hU : 1 ≤ U) :
    ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, f a / (a : ℂ) =
      psum f U / (U : ℂ) + ∫ t in Set.Ioc 1 U, psum f t / (t : ℂ) ^ 2 := by
  let f0 : ℕ → ℂ := fun a => if a = 0 then 0 else f a
  have hder (t : ℝ) (ht : t ∈ Set.Icc 1 U) :
      deriv (fun x : ℝ => (x : ℂ)⁻¹) t = -1 / (t : ℂ) ^ 2 :=
    (inv_deriv t (by linarith [ht.1])).deriv
  have hc : ContinuousOn (fun t : ℝ => -1 / (t : ℂ) ^ 2) (Set.Icc 1 U) := by
    apply continuousOn_const.div (Complex.continuous_ofReal.continuousOn.pow 2)
    intro x hx
    apply pow_ne_zero
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
  have hi : IntegrableOn (deriv (fun x : ℝ => (x : ℂ)⁻¹)) (Set.Icc 1 U) := by
    exact (hc.integrableOn_compact isCompact_Icc).congr_fun (fun t ht => (hder t ht).symm) measurableSet_Icc
  have hab := sum_mul_eq_sub_integral_mul₀ f0 (by simp [f0]) U
    (fun t ht => (inv_deriv t (by linarith [ht.1])).differentiableAt) hi
  have hs : ∀ t : ℝ, ∑ a ∈ Finset.Icc 0 ⌊t⌋₊, f0 a = psum f t := by
    intro t
    exact zero_ext_sum f ⌊t⌋₊
  have hleft : (∑ a ∈ Finset.Icc 0 ⌊U⌋₊, (a : ℂ)⁻¹ * f0 a) =
      ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, f a / (a : ℂ) := by
    calc
      _ = ∑ a ∈ Finset.Icc 0 ⌊U⌋₊, (if a = 0 then 0 else f a / (a : ℂ)) := by
        apply sum_congr rfl
        intro a ha
        by_cases h : a = 0 <;> simp [f0, h, div_eq_mul_inv, mul_comm]
      _ = _ := zero_ext_sum _ _
  simp only [Complex.ofReal_natCast] at hab
  rw [hleft, hs] at hab
  have heq : (∫ t in Set.Ioc 1 U, deriv (fun x : ℝ => (x : ℂ)⁻¹) t *
      ∑ a ∈ Finset.Icc 0 ⌊t⌋₊, f0 a) =
      -(∫ t in Set.Ioc 1 U, psum f t / (t : ℂ) ^ 2) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change deriv (fun x : ℝ => (x : ℂ)⁻¹) t * (∑ a ∈ Finset.Icc 0 ⌊t⌋₊, f0 a) = -(psum f t / (t : ℂ)^2)
    rw [hs t, hder t ⟨ht.1.le, ht.2⟩]
    ring
  rw [heq] at hab
  simpa [div_eq_mul_inv, mul_comm, sub_neg_eq_add] using hab

end T1333
