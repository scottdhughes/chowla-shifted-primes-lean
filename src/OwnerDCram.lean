import OwnerDMob

/-!
Audit check before WCram: `Weighted.MainDCram` (thm:divisor from thm:weighted, the form of
thm:cramer) is provable as frozen, from `TruncPlan.RecipAbs`. `B0` is the one of `WCramBody`.
-/

namespace OwnerDCram

theorem mainDCram (hR : TruncPlan.RecipAbs) : Weighted.MainDCram := by
  intro hW C hC
  obtain ⟨D, hD⟩ := hR
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 2 le_rfl)
  obtain ⟨B0, hB⟩ := hW C hC
  refine ⟨B0, ?_⟩
  intro η fa ν hη hη2 hfa hν
  obtain ⟨K, x0, hK⟩ := hB (2 * D * C) η fa ν (by positivity) hη hη2 hfa hν
  refine ⟨|K| * Real.exp ((C : ℝ) * D), max x0 3, ?_⟩
  intro x hx f w hf hfb hw1 hw2
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hmain := hK x hx0 (fun n : ℕ => (TypeI.tau C n : ℝ)) (C : ℝ) f w (OwnerDMob.tauR_multNN C)
    (fun n _ => le_rfl) (Nat.cast_nonneg C) le_rfl (OwnerDMob.density_tau C hC D hD x) hf hfb hw1 hw2
  exact OwnerDMob.finish C hC D K x η _ hη hD hx3 hmain

theorem mainDCram' : Weighted.MainDCram := mainDCram AuditTR.n54

end OwnerDCram
