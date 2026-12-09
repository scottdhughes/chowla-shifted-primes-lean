import ParPins

namespace ParPinPf6

theorem czPin : ParPins.CZPin := by
  intro w
  unfold Rough.cZ
  refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  rw [one_le_div (by linarith)]
  linarith

end ParPinPf6

