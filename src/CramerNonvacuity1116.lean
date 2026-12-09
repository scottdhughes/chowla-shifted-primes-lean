import Mathlib
namespace CramerNonvacuity1116
/-- Every fixed real lower exponent leaves an eventual nonempty interval of allowed w. -/
def WRange : Prop :=
  ∀ B0 : ℝ, ∃ x0 : ℝ, 1 < x0 ∧ ∀ x : ℝ, x0 ≤ x →
    ∃ w : ℝ, Real.log x ^ B0 ≤ w ∧
      w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ))
end CramerNonvacuity1116
