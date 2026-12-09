import ParPins

namespace ParPinPf3

open ArithmeticFunction

theorem norm_mu_le (n : ℕ) : ‖Par.mu n‖ ≤ 1 := by
  unfold Par.mu
  rw [Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := n))

theorem norm_lam_le (n : ℕ) : ‖Par.lam n‖ ≤ 1 := by
  unfold Par.lam
  rw [Complex.norm_intCast]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [liouville_apply hn]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

theorem muLamPin : ParPins.MuLamPin := by
  refine ⟨⟨?_, ?_, norm_mu_le⟩, ⟨?_, ?_, norm_lam_le⟩, ?_⟩
  · simp [Par.mu]
  · intro m n hmn
    simp only [Par.mu]
    rw [isMultiplicative_moebius.map_mul_of_coprime hmn]
    push_cast
    ring
  · simp [Par.lam, liouville_apply_one]
  · intro m n _
    simp only [Par.lam]
    rw [liouville_apply_mul]
    push_cast
    ring
  · intro p hp
    refine ⟨?_, ?_⟩
    · simp [Par.mu, moebius_apply_prime hp]
    · simp [Par.lam, liouville_apply hp.ne_zero, cardFactors_apply_prime hp]

end ParPinPf3

