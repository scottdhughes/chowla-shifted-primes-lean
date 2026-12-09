import AmpStmt

open scoped BigOperators

namespace Amp

theorem F_indicator {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) :
    F bands T n = if (∀ i ∈ T, 1 ≤ omega bands i n) ∧
      (∀ j ∈ before T, omega bands j n = 0) then (1 : ℚ) else 0 := by
  classical
  rw [F, Finset.prod_boole, Finset.prod_boole]
  split_ifs <;> simp_all

theorem F_zero_or_one {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) : F bands T n = 0 ∨ F bands T n = 1 := by
  rw [F_indicator]
  split_ifs <;> simp

theorem F_one_iff {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) :
    F bands T n = 1 ↔ (∀ i ∈ T, 1 ≤ omega bands i n) ∧
      (∀ j ∈ before T, omega bands j n = 0) := by
  rw [F_indicator]
  split_ifs <;> simp_all

theorem F_one_iff_initial {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) :
    F bands T n = 1 ↔
      T ⊆ Finset.univ.filter (fun i => 1 ≤ omega bands i n) ∧
      ∀ i ∈ T, ∀ j ∈ Finset.univ.filter (fun j => 1 ≤ omega bands j n),
        j < i → j ∈ T := by
  classical
  rw [F_one_iff]
  constructor
  · rintro ⟨hT, hB⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT i hi⟩
    · intro i hi j hj hji
      by_contra hjT
      have hjB : j ∈ before T := by
        simp only [before, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hjT, lt_of_lt_of_le hji (Finset.le_sup hi)⟩
      have hp := (Finset.mem_filter.mp hj).2
      have hz := hB j hjB
      omega
  · rintro ⟨hT, hI⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      exact (Finset.mem_filter.mp (hT hi)).2
    · intro j hj
      have hj' : j ∉ T ∧ j.val < T.sup (fun i => i.val) := by
        simpa only [before, Finset.mem_filter, Finset.mem_univ, true_and] using hj
      by_contra hn
      have hp : 1 ≤ omega bands j n := by omega
      obtain ⟨i, hi, hji⟩ := Finset.lt_sup_iff.mp hj'.2
      exact hj'.1 (hI i hi j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) hji)

end Amp
