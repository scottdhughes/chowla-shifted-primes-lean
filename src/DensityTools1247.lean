import WeightedPlan

namespace Sol1247Density
open Finset

theorem prime_sum_split (F : ℕ → ℝ) (y y' : ℝ) (hy : 0 ≤ y) (hyy : y ≤ y') :
    ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter Nat.Prime, F q / (q : ℝ) =
      ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), F q / (q : ℝ) +
        ∑ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, F q / (q : ℝ) := by
  classical
  rw [← Finset.sum_union]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hq : y < (q : ℝ)
      · exact Or.inl ⟨⟨h1, h2⟩, hp, hq⟩
      · exact Or.inr ⟨⟨h1, Nat.le_floor (le_of_not_gt hq)⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp, _⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2⟩, hp⟩
      · exact ⟨⟨h1, le_trans h2 (Nat.floor_le_floor hyy)⟩, hp⟩
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq1 hq2
    have h3 : (q : ℝ) ≤ y := le_trans (Nat.cast_le.mpr hq2.1.2) (Nat.floor_le hy)
    linarith [hq1.2.2]

end Sol1247Density
