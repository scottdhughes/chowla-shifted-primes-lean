import CramerPlan

/-!
# Local proof (NOT submitted): `CramerPlan.PrimePowers`, from Mathlib's `Chebyshev.psi_sub_theta_eq_sum_not_prime`
and `Chebyshev.psi_sub_theta_le` (`ψ x - θ x ≤ 2 √x log x` for `x ≥ 1`).
-/

namespace CramerPrimePowersLocal

open Finset

theorem primePowers : CramerPlan.PrimePowers := by
  intro N
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hset : (Icc 1 N).filter (fun n : ℕ => ¬ n.Prime) =
        (Ioc 0 ⌊(N : ℝ)⌋₊).filter (fun n : ℕ => ¬ n.Prime) := by
      rw [Nat.floor_natCast]
      congr 1
    rw [hset, ← Chebyshev.psi_sub_theta_eq_sum_not_prime]
    have h := Chebyshev.psi_sub_theta_le hN1
    have hsq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    rw [hsq] at h
    exact h

end CramerPrimePowersLocal
