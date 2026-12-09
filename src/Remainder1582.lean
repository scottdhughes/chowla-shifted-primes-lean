import Mathlib

open Complex

namespace OmegaSDExtract1582

theorem remainder_algebra (gz gr a z r : ℂ) :
    (gz - a * z) - (gr - a * r) = gz - gr - a * (z - r) := by ring

theorem second_order_remainder (G : ℂ → ℂ) (s : Set ℂ) (hs : Convex ℝ s)
    (hG : ∀ w ∈ s, DifferentiableAt ℂ G w)
    (hG' : ∀ w ∈ s, DifferentiableAt ℂ (deriv G) w)
    (S2 : ℝ) (hbound : ∀ w ∈ s, ‖deriv (deriv G) w‖ ≤ S2)
    (r z : ℂ) (hr : r ∈ s) (hz : z ∈ s) :
    ‖G z - G r - deriv G r * (z - r)‖ ≤ S2 * ‖z - r‖ ^ 2 := by
  have hS : 0 ≤ S2 := (norm_nonneg _).trans (hbound r hr)
  have hsub : segment ℝ r z ⊆ s := hs.segment_subset hr hz
  have hball : segment ℝ r z ⊆ Metric.closedBall r ‖z - r‖ := by
    apply (convex_closedBall r ‖z - r‖).segment_subset
    · simp
    · simp [Metric.mem_closedBall, dist_eq_norm]
  have hder (w : ℂ) (hw : w ∈ segment ℝ r z) :
      ‖deriv G w - deriv G r‖ ≤ S2 * ‖z - r‖ := by
    have hfirst := hs.norm_image_sub_le_of_norm_deriv_le hG' hbound hr (hsub hw)
    have hnorm : ‖w - r‖ ≤ ‖z - r‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball hw
    exact hfirst.trans (mul_le_mul_of_nonneg_left hnorm hS)
  have hH (w : ℂ) (hw : w ∈ segment ℝ r z) :
      HasDerivWithinAt (fun v => G v - deriv G r * v)
        (deriv G w - deriv G r) (segment ℝ r z) w := by
    convert ((hG w (hsub hw)).hasDerivAt.sub
      ((hasDerivAt_id w).const_mul (deriv G r))).hasDerivWithinAt using 1 <;> simp
    rfl
  have h := (convex_segment r z).norm_image_sub_le_of_norm_hasDerivWithin_le
    hH hder (left_mem_segment ℝ r z) (right_mem_segment ℝ r z)
  have hid : (G z - deriv G r * z) - (G r - deriv G r * r) =
      G z - G r - deriv G r * (z - r) :=
        remainder_algebra (G z) (G r) (deriv G r) z r
  simpa only [hid, pow_two, mul_assoc] using h

end OmegaSDExtract1582
