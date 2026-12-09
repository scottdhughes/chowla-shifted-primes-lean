import TauTools1247

namespace Sol1247DC

theorem dcFacts : WPlan.DCFacts := by
  refine ⟨TruncPinsPf1211.tau_at_one, tau_mult, tau_prime, tau_mono, tau_prime_prod, ?_⟩
  intro C
  refine ⟨?_, ?_, fun n => Nat.cast_nonneg _⟩
  · change (TypeI.tau C 1 : ℝ) = 1
    rw [TruncPinsPf1211.tau_at_one, Nat.cast_one]
  · intro m n h
    change (TypeI.tau C (m*n) : ℝ) = _
    rw [tau_mult C m n h, Nat.cast_mul]

end Sol1247DC
