import AmpStmt

namespace Amp

theorem initial_exists {N K : ℕ} (S : Finset (Fin N)) (hK : K ≤ S.card) :
    ∃ T : Finset (Fin N), T.card = K ∧ T ⊆ S ∧
      ∀ i ∈ T, ∀ j ∈ S, j < i → j ∈ T := by
  classical
  let e := S.orderIsoOfFin rfl
  let f : Fin K → Fin N := fun i => (e (Fin.castLE hK i)).val
  let T := Finset.univ.image f
  have hf : Function.Injective f := by
    intro i j hij
    have he : e (Fin.castLE hK i) = e (Fin.castLE hK j) := Subtype.ext hij
    have hc := e.injective he
    exact Fin.ext (congrArg (fun x : Fin S.card => x.val) hc)
  refine ⟨T, ?_, ?_, ?_⟩
  · simp [T, Finset.card_image_of_injective _ hf]
  · intro i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact (e (Fin.castLE hK a)).property
  · intro i hi j hj hji
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    let b : Fin S.card := e.symm ⟨j, hj⟩
    have hb : b < Fin.castLE hK a := by
      apply e.lt_iff_lt.mp
      change (e b).val < (e (Fin.castLE hK a)).val
      simpa [b, f] using hji
    have hbK : b.val < K := lt_trans hb a.isLt
    refine Finset.mem_image.mpr ⟨⟨b.val, hbK⟩, Finset.mem_univ _, ?_⟩
    change (e (Fin.castLE hK ⟨b.val, hbK⟩)).val = j
    have hc : Fin.castLE hK ⟨b.val, hbK⟩ = b := Fin.ext rfl
    rw [hc]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)

theorem initial_unique {N : ℕ} {S T U : Finset (Fin N)}
    (hT : T ⊆ S) (hU : U ⊆ S) (hcard : T.card = U.card)
    (hTi : ∀ i ∈ T, ∀ j ∈ S, j < i → j ∈ T)
    (hUi : ∀ i ∈ U, ∀ j ∈ S, j < i → j ∈ U) : T = U := by
  classical
  by_cases hTU : T ⊆ U
  · exact Finset.eq_of_subset_of_card_le hTU hcard.ge
  · obtain ⟨i, hiT, hiU⟩ := Finset.not_subset.mp hTU
    have hUT : U ⊆ T := by
      intro j hjU
      rcases lt_trichotomy j i with hji | hji | hij
      · exact hTi i hiT j (hU hjU) hji
      · exact hji ▸ hiT
      · exact (hiU (hUi j hjU i (hT hiT) hij)).elim
    exact (Finset.eq_of_subset_of_card_le hUT hcard.le).symm

end Amp
