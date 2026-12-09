import Par2Plan

/-!
# Parity2, step (5): `Par2Plan.PrimeLower`

Imports the frozen plan file `Par2Plan` only (with it `Par2Defs`, `ModuliDefs`, `FundLemmaDefs`, `BVDefs`).
Fresh namespace `Par2PrimeLower1572`.

`Moduli.DyadicIn` gives `c0 > 0`, `y0` with `c0 y / log y ≤ #{primes in (y, 2y]}` for `y ≥ y0`. At `y = x/2`
(`2 (x/2) = x`, so the dyadic count is a sub-count of the primes `≤ ⌊x⌋₊`), for `x ≥ max 4 (2 y0)`:
`(c0/2) x / log x ≤ c0 (x/2) / log (x/2) ≤ dyadicCount (x/2) ≤ π(⌊x⌋₊)`, using `0 < log (x/2) ≤ log x`.
So `c = c0/2`, `x5 = max 4 (2 y0)`.
-/

namespace Par2PrimeLower1572

open Finset

/-- `π(X)` as the number of primes in `Icc 1 X`. -/
theorem primeCounting_eq_card (X : ℕ) :
    Nat.primeCounting X = ((Icc 1 X).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
  · rintro ⟨⟨_, h2⟩, h3⟩
    exact ⟨by omega, h3⟩

/-- The primes of `(x/2, x]` are among the primes `≤ ⌊x⌋₊`: `dyadicCount (x/2) ≤ π(⌊x⌋₊)`, for every real `x`. -/
theorem dyadicCount_half_le (x : ℝ) :
    Moduli.dyadicCount (x / 2) ≤ Nat.primeCounting ⌊x⌋₊ := by
  rw [primeCounting_eq_card, Moduli.dyadicCount]
  have h2 : 2 * (x / 2) = x := by ring
  rw [h2]
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

/-- Step (5) of the route: `Moduli.DyadicIn → ∃ c > 0, ∃ x5, ∀ x ≥ x5, c x / log x ≤ π(⌊x⌋₊)`. -/
theorem primeLower : Par2Plan.PrimeLower := by
  intro hD
  obtain ⟨c0, hc0, y0, hy0⟩ := hD
  refine ⟨c0 / 2, max 4 (2 * y0), by positivity, ?_⟩
  intro x hx
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hxy : y0 ≤ x / 2 := by
    have h := (le_max_right _ _).trans hx
    linarith
  have hloghalf : 0 < Real.log (x / 2) := Real.log_pos (by linarith)
  have hlogle : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hraw : c0 * (x / 2) / Real.log (x / 2) ≤ (Moduli.dyadicCount (x / 2) : ℝ) := hy0 (x / 2) hxy
  have hnum : 0 ≤ c0 * (x / 2) := mul_nonneg hc0.le (by linarith)
  have hcmp : c0 / 2 * x / Real.log x ≤ c0 * (x / 2) / Real.log (x / 2) := by
    calc c0 / 2 * x / Real.log x = c0 * (x / 2) / Real.log x := by ring
      _ ≤ c0 * (x / 2) / Real.log (x / 2) := div_le_div_of_nonneg_left hnum hloghalf hlogle
  have hcount : (Moduli.dyadicCount (x / 2) : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    exact_mod_cast dyadicCount_half_le x
  linarith

end Par2PrimeLower1572
