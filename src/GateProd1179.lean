import ParPlan

namespace GateProd1179
open Finset

noncomputable def primes (y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊y⌋₊).filter Nat.Prime

noncomputable def reciprocalSum (y : ℝ) : ℝ :=
  ∑ p ∈ primes y, (1 : ℝ) / p

noncomputable def eulerProduct (y : ℝ) : ℝ :=
  ∏ p ∈ primes y, (1 - (1 : ℝ) / p)⁻¹

theorem factor_identity (a : Real) (ha : a ≠ 0) (hb : a - 1 ≠ 0) :
    Inv.inv (1 - 1 / a) = a / (a - 1) := by
  field_simp

theorem eulerProduct_eq_cZ (y : ℝ) : eulerProduct y = Rough.cZ y := by
  apply prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  exact factor_identity (p : ℝ) (by linarith) (by linarith)

theorem main (hCZ : ParPlan.CZLog) : ParPlan.MertensProd := by
  obtain ⟨C, hC⟩ := hCZ
  refine ⟨C, fun y hy => ?_⟩
  change eulerProduct y ≤ _
  rw [eulerProduct_eq_cZ]
  exact hC y hy

end GateProd1179
