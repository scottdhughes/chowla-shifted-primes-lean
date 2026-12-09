import ParPlan

/-!
# Price1172MA: local draft proof of `ParPlan.MultOfAdditive`

Imports only the frozen `ParPlan` (sha256 409bfa24b8b6c542...). Fresh namespace `Price1172`.

* `additive_one` : `Par.Additive u → u 1 = 0` (the pair `(1, 1)` is coprime). Nothing else is used about `u`
 at `1`, and nothing at all about `u 0`.
* `multOfAdditive` : `ParPlan.MultOfAdditive`. `Mob.MultD` asks `f 1 = 1`, `f (m n) = f m f n` for coprime
 `m, n` (all naturals, `0` included: the only coprime pairs containing `0` are `(0, 1)` and `(1, 0)`), and
 `‖f n‖ ≤ 1` for every `n` (each factor has norm exactly `1`; for `M = 0` the phase is `x / 0 = 0`).
-/

namespace Price1172

open Finset

/-- An additive `u` vanishes at `1`. -/
theorem additive_one {d : ℕ} {u : ℕ → Fin d → ℤ} (hu : Par.Additive u) : u 1 = 0 := by
  have h := hu 1 1 (Nat.coprime_one_left 1)
  rw [mul_one] at h
  -- h : u 1 = u 1 + u 1
  have h2 := congrArg (fun v => v - u 1) h
  simpa using h2.symm

/-- `ParPlan.MultOfAdditive`. -/
theorem multOfAdditive : ParPlan.MultOfAdditive := by
  intro d M u t hu
  have h1 : u 1 = 0 := additive_one hu
  refine ⟨?_, ?_, ?_⟩
  · simp [h1]
  · intro m n hmn
    beta_reduce
    rw [hu m n hmn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [← Complex.exp_add]
    congr 1
    simp only [Pi.add_apply, Int.cast_add]
    ring
  · intro n
    beta_reduce
    rw [norm_prod]
    refine le_of_eq (Finset.prod_eq_one (fun j _ => ?_))
    have hre : 2 * (Real.pi : ℂ) * Complex.I * ((t j : ℕ) : ℂ) * (u n j : ℂ) / (M : ℂ) =
        ((2 * Real.pi * ((t j : ℕ) : ℝ) * (u n j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hre, Complex.norm_exp_ofReal_mul_I]

end Price1172
