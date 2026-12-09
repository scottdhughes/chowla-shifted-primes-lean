import TitchPlan
import OwnerTitch2

namespace TitchTwistOne1325
open Finset Titch

lemma exp_shift_deriv (n : ℕ) (a s : ℂ) :
    iteratedDeriv n (fun z : ℂ => Complex.exp (a * (z - 1))) s =
      a ^ n * Complex.exp (a * (s - 1)) := by
  have he : (fun z : ℂ => Complex.exp (a * (z - 1))) =
      fun z => Complex.exp (-a) * Complex.exp (a * z) := by
    funext z
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  rw [← mul_assoc, mul_comm (Complex.exp (-a)), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma weighted_deriv (n : ℕ) (a : ℂ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 1) :
    iteratedDeriv n (fun s => Complex.exp (a * (s - 1)) * f s) 1 / (n.factorial : ℂ) =
      ∑ j ∈ range (n + 1), a ^ j / (j.factorial : ℂ) *
        (iteratedDeriv (n - j) f 1 / ((n - j).factorial : ℂ)) := by
  have he : ContDiffAt ℂ n (fun s : ℂ => Complex.exp (a * (s - 1))) 1 := by fun_prop
  rw [iteratedDeriv_fun_mul he hf.contDiffAt, sum_div]
  apply sum_congr rfl
  intro j hj
  rw [exp_shift_deriv]
  simp only [sub_self, mul_zero, Complex.exp_zero, mul_one]
  have hjn : j ≤ n := by have := mem_range.mp hj; omega
  have hfac : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n-j).factorial : ℂ) = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj0 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hnj0 : ((n-j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-j)
  have hn0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  linear_combination (a ^ j * iteratedDeriv (n - j) f 1) * hfac

lemma base_analytic (k : ℕ) : AnalyticAt ℂ (fun s : ℂ => zeta1 s ^ k / s) 1 := by
  exact ((OwnerTitch.zeta1_analytic 1).pow k).div (analyticAt_id) one_ne_zero

lemma resPoly_deriv (n : ℕ) (U : ℂ → ℂ) (T : ℝ) (hU : AnalyticAt ℂ U 1) :
    ResPoly (n + 1) U T = iteratedDeriv n
      (fun s : ℂ => Complex.exp ((T : ℂ) * (s - 1)) * (zeta1 s ^ (n+1) * U s / s)) 1 /
      (n.factorial : ℂ) := by
  have hf : AnalyticAt ℂ (fun s : ℂ => zeta1 s ^ (n+1) * U s / s) 1 :=
    (((OwnerTitch.zeta1_analytic 1).pow (n+1)).mul hU).div analyticAt_id one_ne_zero
  rw [weighted_deriv n (T : ℂ) _ hf]
  simp [ResPoly, resCoeff]

lemma cpow_shift (m : ℕ) (hm : 1 ≤ m) (s : ℂ) :
    (m : ℂ) ^ (-s) = (1 / (m : ℂ)) * Complex.exp (-(Real.log m : ℂ) * (s - 1)) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hm0]
  have hl : (Real.log m : ℂ) = Complex.log (m : ℂ) := Complex.natCast_log
  rw [hl]
  have hi : (1 : ℂ) / m = Complex.exp (-Complex.log (m : ℂ)) := by
    rw [Complex.exp_neg, Complex.exp_log hm0, one_div]
  rw [hi, ← Complex.exp_add]
  congr 1
  ring

theorem twistOne : TitchPlan.TwistOne := by
  intro k m T hm
  rcases k with _ | n
  · simp [ResPoly]
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hU : AnalyticAt ℂ (fun s : ℂ => (m : ℂ) ^ (-s)) 1 := by
    have hd : Differentiable ℂ (fun s : ℂ => (m : ℂ) ^ (-s)) :=
      fun _ => ((differentiableAt_id.neg).const_cpow (Or.inl hm0))
    exact hd.analyticAt 1
  rw [resPoly_deriv n _ T hU, resPoly_deriv n _ (T - Real.log m) analyticAt_const]
  have he : (fun s : ℂ => Complex.exp ((T : ℂ) * (s - 1)) *
      (zeta1 s ^ (n+1) * (m : ℂ) ^ (-s) / s)) =
      fun s => (1 / (m : ℂ)) * (Complex.exp (((T - Real.log m : ℝ) : ℂ) * (s - 1)) *
        (zeta1 s ^ (n+1) * 1 / s)) := by
    funext s
    rw [cpow_shift m hm]
    push_cast
    rw [sub_mul, Complex.exp_sub]
    rw [neg_mul, Complex.exp_neg]
    ring
  rw [he, iteratedDeriv_const_mul_field]
  ring

end TitchTwistOne1325
