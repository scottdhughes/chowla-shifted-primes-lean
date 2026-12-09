import MsDefs
import Primitive1048

namespace MuPrice1048

open Finset

theorem swik_uses_exact_mathlib_primitivity (h : ArcsMS.SWIK)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 2 < q →
      χ.IsPrimitive → ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        C * Real.sqrt q * x * Real.log x ^ (-A) :=
  h A hA

theorem primitive_uniform_bound (hSW : ArcsMS.SWIK) (hPNT : ArcsMS.MuPNT)
    (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ) (ψ : DirichletCharacter ℂ f),
      1 ≤ f → ψ.IsPrimitive → ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ψ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        K * Real.sqrt f * x * Real.log x ^ (-A) := by
  obtain ⟨CP, hCP⟩ := hPNT A hA
  obtain ⟨CW, hCW⟩ := hSW A hA
  let K : ℝ := |CP| + |CW| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hPK : CP ≤ K := by dsimp [K]; linarith [le_abs_self CP, abs_nonneg CW]
  have hWK : CW ≤ K := by dsimp [K]; linarith [le_abs_self CW, abs_nonneg CP]
  refine ⟨K, hK, ?_⟩
  intro f ψ hf hp x hx
  have hx0 : 0 ≤ x := by linarith
  have hlogbase : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogbase _
  by_cases hf1 : f = 1
  · subst f
    rw [level_one_sum ψ]
    simpa using (hCP x hx).trans (by
      gcongr)
  · have hf2 : f ≠ 2 := by
      intro h
      subst f
      exact no_primitive_mod_two ψ hp
    have hfg : 2 < f := by omega
    exact (hCW f ψ hfg hp x hx).trans (by gcongr)

end MuPrice1048
