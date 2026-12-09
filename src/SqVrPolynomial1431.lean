import SqModelPlan

namespace SqVrPolynomial1431

lemma cube_gap (u t : Real) :
    (1+t)^3 - (1+u*t) = (3-u)*t + 3*t^2 + t^3 := by ring

lemma cube_envelope (u t : Real) (hu : u <= 3) (ht : 0 <= t) :
    1+u*t <= (1+t)^3 := by
  apply sub_nonneg.mp
  rw [cube_gap]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hu) ht)
    (mul_nonneg (by norm_num) (sq_nonneg t))) (pow_nonneg ht 3)

lemma exponential_budget (s : Real) : s/1500-s/250 = -s/300 := by ring

end SqVrPolynomial1431
