import ModuliLowDefs
import OwnerModuliHyps

/-!
Audit bridge for ModuliLow, chain side: `ModuliLow.LowIn` from the kernel-checked `ThmCof.Low2Body`
(same band data as `OwnerModuliHyps.cofIn`).
-/

namespace OwnerModuliLowChain

open Finset OwnerModuliHyps

/-- Theorem thm:low, second estimate, in the frozen file's words. -/
theorem lowIn (h : ThmCof.Low2Body) : ModuliLow.LowIn := by
  intro A hA
  obtain ⟨B, hB⟩ := h A hA
  refine ⟨B, ?_⟩
  intro c κ θ hc hθ hθ2 hκ hκθ hκ3
  obtain ⟨K0, hK0, Cflat0, hCf⟩ := hB c κ θ hc hθ hθ2 hκ hκθ hκ3
  refine ⟨K0, hK0, Cflat0, ?_⟩
  intro Cflat hCflat ν hν0
  obtain ⟨C, x0, hx⟩ := hCf Cflat hCflat ν hν0
  refine ⟨C, x0, ?_⟩
  intro x hxx w1 w wc hw1 hw1' ht hθw hwc1 hwc2
  have key := hx x hxx w1 (data K0 c w) rfl (fun _ => 1) wc hw1 hw1' ⟨fun i => rfl, ht, hθw⟩
    (fun p => by simp) hwc1 hwc2
  have hG : (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw wc n : ℝ)) : ℂ)) =
      (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw wc n : ℝ)) : ℂ)) := rfl
  calc ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
        ‖Moduli.Sh K0 c w (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw wc n : ℝ)) : ℂ)) ν x h‖
      = ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
        ‖ThmCof.Sh (data K0 c w) (EngineEnd.sig fun _ => 1)
          (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw wc n : ℝ)) : ℂ)) ν x h‖ := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [sh_eq, hG]
    _ ≤ C * x * Real.log x ^ (-A) := key

/-- The low-start theorem's second estimate from the four literature inputs of the chain (no Shiu). -/
theorem lowInFinal (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    ModuliLow.LowIn := lowIn (AuditNoShiuFinal.low hF hk hf hs).2

end OwnerModuliLowChain
