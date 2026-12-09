import BVDefs
import SolutionBombieriVinogradov1965

/-!
Bridge: `BV.BVIn` (the Mathlib-only Bombieri–Vinogradov interface) from the theorem
`LeanLabBV.PNTPort.BVMax.bvPiPi` of the ported goldbach-lean entry bombierivinogradov1965
(`vendor/bv_goldbach`, namespace renamed `LeanLab` → `LeanLabBV`).
-/

namespace OwnerBVBridge

open Finset

lemma piAP_eq (q a : ℕ) (y : ℝ) : LeanLabBV.PNTPort.BVMax.piAP y q a = BV.piAP q a y := by
  unfold LeanLabBV.PNTPort.BVMax.piAP LeanLabBV.PNTPort.BVMax.piN BV.piAP
  congr 2
  ext p
  simp only [mem_filter, mem_Icc]
  tauto

/-- The Bombieri-Vinogradov theorem in the frozen file's words. -/
theorem bvIn : BV.BVIn := by
  intro A hA
  obtain ⟨B, hB, K, h⟩ := LeanLabBV.PNTPort.BVMax.bvPiPi A hA
  refine ⟨B, hB, K, fun x hx a ha y hy => ?_⟩
  have key := h x hx a ha y hy
  simp only [piAP_eq] at key
  exact key

end OwnerBVBridge
