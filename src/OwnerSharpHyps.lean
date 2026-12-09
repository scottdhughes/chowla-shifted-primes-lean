import SharpDefs
import OwnerBVBridge
import OwnerModuliHyps
import AuditFundLemma
import OwnerSharpBridge

/-!
Audit composition for Sharp: the hypotheses of `Sharp.Main1` and `Sharp.Main2`, each from a statement that is
already kernel-checked, in ONE environment (the chain and the ported Bombieri-Vinogradov development together). No
hypothesis is left: with the module's targets as variables the two sentences of prop:sharp have no literature input.
-/

namespace OwnerSharpHyps

theorem final1 (h : Sharp.Main1) : Sharp.Body1 := h OwnerBVBridge.bvIn OwnerModuliHyps.dyadicIn

theorem final2 (h : Sharp.Main2) : Sharp.Body2 :=
  h OwnerBVBridge.bvIn AuditFundLemma.lower OwnerModuliHyps.dyadicIn OwnerModuliHyps.bandEst

/-- Theorem thm:mobius fails with `o(x / log x)`, from the module's first target alone. -/
theorem mob_sharp (h : Sharp.Main1) (ν : ℤ) (hν : ν ≠ 0) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ f : ℕ → ℂ, Mob.MultD f →
        ‖OwnerSharpBridge.mobExpr f ν x‖ ≤ ε * x / Real.log x :=
  OwnerSharpBridge.mob_sharp (final1 h) ν hν

/-- Theorem thm:cramer fails with `o(x / log x)`, whatever `B0` is, from the module's second target alone. -/
theorem cram_sharp (h : Sharp.Main2) (B0 : ℝ) (ν : ℤ) (hν : ν ≠ 0) (hev : Even ν) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (f : ℕ → ℂ) (w : ℝ), Mob.MultD f →
        Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖OwnerSharpBridge.cramExpr f w ν x‖ ≤ ε * x / Real.log x :=
  OwnerSharpBridge.cram_sharp (final2 h) B0 ν hν hev

end OwnerSharpHyps
