import ParPlan
import ParPins

/-! Local roots for `Par.MainMu` and `Par.MainLam`.

Each root assumes exactly four frozen statements, in this order:
`ParPlan.CramerStep`, `ParPlan.ModelBound`, `ParPlan.LogRemoval`, `ParPins.MuLamPin`.
Nothing of them is re-proved here. `Cramer.CramerBody` gives a `B0` with `Par.CramerAt B0`
by unfolding the two definitions (the content of the pin `ParPins.CramerPin`, which is `Iff.rfl`). -/

namespace Root1174

open Finset

/-- The common skeleton of the two roots: CramerBody, MultD h, a model bound for `h` at every
`w = L^B` with `B ≥ 1`, CramerStep and LogRemoval give `ParBody h`. -/
theorem parBody_of (hCS : ParPlan.CramerStep) (hLR : ParPlan.LogRemoval) (h : ℕ → ℂ)
    (hM : Mob.MultD h) (hC : Cramer.CramerBody)
    (hmodel : ∀ B : ℝ, 1 ≤ B → ∀ (η : ℝ) (ν : ℤ), 0 < η → ν ≠ 0 → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw (Real.log x ^ B) n : ℝ) : ℂ) * Mob.atInt h ((n : ℤ) + ν)‖ ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)) :
    Par.ParBody h := by
  intro η ν hη hν
  obtain ⟨B0, hB0⟩ := hC
  have hCA : Par.CramerAt B0 := hB0
  obtain ⟨C, x0, hS⟩ := hCS B0 h hCA hM
    (fun η' ν' hη' hν' => hmodel (max B0 1) (le_max_right _ _) η' ν' hη' hν') η ν hη hν
  exact hLR h ν η C x0 hM.2.2 hη hS

theorem mainMu_of (hCS : ParPlan.CramerStep) (hMB : ParPlan.ModelBound) (hLR : ParPlan.LogRemoval)
    (hPin : ParPins.MuLamPin) : Par.MainMu := by
  intro hC hMob
  refine parBody_of hCS hLR Par.mu hPin.1 hC ?_
  intro B hB η ν hη hν
  obtain ⟨C, x0, hx⟩ := hMB hMob B η ν hB hη hν
  exact ⟨C, x0, fun x hx' => (hx x hx').1⟩

theorem mainLam_of (hCS : ParPlan.CramerStep) (hMB : ParPlan.ModelBound) (hLR : ParPlan.LogRemoval)
    (hPin : ParPins.MuLamPin) : Par.MainLam := by
  intro hC hMob
  refine parBody_of hCS hLR Par.lam hPin.2.1 hC ?_
  intro B hB η ν hη hν
  obtain ⟨C, x0, hx⟩ := hMB hMob B η ν hB hη hν
  exact ⟨C, x0, fun x hx' => (hx x hx').2⟩

end Root1174
