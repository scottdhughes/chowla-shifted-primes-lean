import SqMarkedArith1434

namespace SqMarked1434
open Finset Classical

lemma gr_reduction (h75 : SqPlan.VrClosed) (ν : ℤ) (w : ℝ) (r : ℕ)
    (I : Finset ℕ) (N : ℕ → ℕ) (f : ℕ → ℂ) (hN : ∀ n ∈ I, 1 ≤ N n) :
    ‖∑ n ∈ I, f n * ((SqPlan.Gr ν w r (N n) : ℝ) : ℂ)‖ ≤
      ‖∑ n ∈ I, f n * ((k ν w r (N n) : ℝ) : ℂ)‖ := by
  have heq : (∑ n ∈ I, f n * ((SqPlan.Gr ν w r (N n) : ℝ) : ℂ)) =
      ((SqPlan.Gr ν w r 1 : ℝ) : ℂ) * ∑ n ∈ I, f n * ((k ν w r (N n) : ℝ) : ℂ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [h75.2.1 ν w r (N n) (hN n hn)]
    change f n * ((SqPlan.Gr ν w r 1 * k ν w r (N n) : ℝ) : ℂ) = _
    push_cast
    ring
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gr_bounds ν w r).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (gr_bounds ν w r).2

end SqMarked1434
