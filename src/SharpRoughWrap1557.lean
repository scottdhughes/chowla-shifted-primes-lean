import SharpPlan
import SharpRough1554
import SharpRoughRest1555

namespace SharpRoughWrap1557

open Finset Classical

/-- The two nested plan filters and the explicit filter have the same members,
including negative cutoffs and all signed shifts, without size assumptions. -/
theorem rough_filter_eq_explicit (ν : ℤ) (x w : ℝ) :
    (SharpPlan.Qset ν x).filter (fun q : ℕ =>
      SharpPlan.Rough w (SharpPlan.shiftNat ν q)) =
    (Icc 1 ((⌊x⌋₊ : ℤ) + ν).toNat).filter (fun q : ℕ =>
      q.Prime ∧ x / 2 < (q : ℝ) ∧
      ∀ p ∈ (((q : ℤ) - ν).toNat).primeFactors, w < (p : ℝ)) := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨hqQ, hr⟩ := mem_filter.mp hq
    obtain ⟨hqI, hp, hlo⟩ := mem_filter.mp hqQ
    exact mem_filter.mpr ⟨hqI, hp, hlo, hr⟩
  · intro hq
    obtain ⟨hqI, hp, hlo, hr⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hqI, hp, hlo⟩, hr⟩

/-- Pointwise membership has precisely the plan's two separate hypotheses. -/
theorem mem_explicit_iff (ν : ℤ) (x w : ℝ) (q : ℕ) :
    q ∈ (Icc 1 ((⌊x⌋₊ : ℤ) + ν).toNat).filter (fun q : ℕ =>
      q.Prime ∧ x / 2 < (q : ℝ) ∧
      ∀ p ∈ (((q : ℤ) - ν).toNat).primeFactors, w < (p : ℝ)) ↔
    q ∈ SharpPlan.Qset ν x ∧ SharpPlan.Rough w (SharpPlan.shiftNat ν q) := by
  classical
  rw [← rough_filter_eq_explicit, mem_filter]

/-- Compose the sieve proof with the all-cutoff assembly, preserving the exact
frozen statement and its order of quantifiers. -/
theorem main : SharpPlan.RoughShift := by
  classical
  intro hBV hLower hD hBand ν hν hEven
  obtain ⟨c, C, x3, hc, h⟩ :=
    SharpRoughRest1555.assemble hBV hLower hD hBand
      (SharpRough1554.rough_shifted_primes_explicit hBV hLower hD hBand) ν hν hEven
  refine ⟨c, C, x3, hc, ?_⟩
  intro x hx w hw
  obtain ⟨hcount, hcw, hpoint⟩ := h x hx w hw
  refine ⟨?_, hcw, ?_⟩
  · simpa only [SharpPlan.cw, rough_filter_eq_explicit] using hcount
  · intro q hq hr
    exact hpoint q ((mem_explicit_iff ν x w q).mpr ⟨hq, hr⟩)

end SharpRoughWrap1557
