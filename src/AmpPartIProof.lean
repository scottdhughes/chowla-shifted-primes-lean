import AmpStmt
import AmpInitial
import AmpSupport

open scoped BigOperators

namespace Amp

/-- The identity also holds at K = 0 and for arbitrary bands. -/
theorem partI_general {N : ℕ} (bands : Fin N → Finset ℕ) (K n : ℕ) :
    (if K ≤ varpi bands n then (1 : ℚ) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard K, F bands T n := by
  classical
  let S := Finset.univ.filter (fun i => 1 ≤ omega bands i n)
  by_cases hK : K ≤ varpi bands n
  · obtain ⟨T, hcard, hTS, hTi⟩ := initial_exists S hK
    have hFT : F bands T n = 1 := (F_one_iff_initial bands T n).mpr ⟨hTS, hTi⟩
    have hmem : T ∈ (Finset.univ : Finset (Fin N)).powersetCard K :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    rw [if_pos hK]
    symm
    rw [Finset.sum_eq_single T]
    · exact hFT
    · intro U hU hne
      rcases F_zero_or_one bands U n with hz | ho
      · exact hz
      · have hUI := (F_one_iff_initial bands U n).mp ho
        have hUC := (Finset.mem_powersetCard.mp hU).2
        have heq : U = T := initial_unique hUI.1 hTS (hUC.trans hcard.symm) hUI.2 hTi
        exact (hne heq).elim
    · intro habs
      exact (habs hmem).elim
  · rw [if_neg hK]
    symm
    apply Finset.sum_eq_zero
    intro T hT
    rcases F_zero_or_one bands T n with hz | ho
    · exact hz
    · have hTS := ((F_one_iff_initial bands T n).mp ho).1
      have hcard := (Finset.mem_powersetCard.mp hT).2
      have hbound := Finset.card_le_card hTS
      have : K ≤ varpi bands n := by
        simpa only [hcard, varpi] using hbound
      exact (hK this).elim

theorem partI_proof : PartI := by
  intro N bands _ _ K _ n
  exact partI_general bands K n

end Amp
