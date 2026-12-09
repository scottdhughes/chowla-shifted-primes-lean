import ConvBasics1458
namespace ConvWeight1458
open SqEvalPlan ConvBasics1458 Finset

theorem local_weight {ν : ℤ} {w : ℝ} {p : ℕ} (hp : p ∈ Qset ν w)
    (hd : ¬p ∣ ν.natAbs) : 1 + cw ν p = ((p:ℝ)-1)/((p:ℝ)-2) := by
  have hp2 : (p:ℝ)-2 ≠ 0 := by
    intro h; have : (p:ℝ) = 2 := by linarith
    exact q_ne_two hp (by exact_mod_cast this)
  simp only [cw, if_neg hd]
  field_simp; ring

theorem weight_product (ν : ℤ) (w : ℝ) (N : ℕ) (hN : N ≠ 0) :
    (∏ p ∈ Qset ν w, (1 + if p ∣ N then cw ν p else 0)) =
      hw ν w N * (if ∀ p ∈ oddP ν, ¬p ∣ N then 1 else 0) := by
  classical
  by_cases hbad : ∀ p ∈ oddP ν, ¬p ∣ N
  · rw [if_pos hbad, mul_one]
    let T := N.primeFactors.filter (fun p:ℕ => (p:ℝ) ≤ w ∧ ¬p ∣ 2*ν.natAbs)
    have hT : T ⊆ Qset ν w := by
      intro p hp
      obtain ⟨hpf,hw,hdiv⟩ := mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpf
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hpr.one_le,Nat.le_floor hw⟩,hpr,hdiv⟩)
    have hEq : (∏ p ∈ T, (1 + if p ∣ N then cw ν p else 0)) = hw ν w N := by
      apply prod_congr rfl
      intro p hp
      obtain ⟨hpf,hw,hdiv⟩ := mem_filter.mp hp
      rw [if_pos (Nat.dvd_of_mem_primeFactors hpf)]
      exact local_weight (hT hp) (fun h => hdiv (dvd_mul_of_dvd_right h 2))
    rw [← hEq]
    symm
    apply prod_subset hT
    intro p hp hpnot
    have hd : ¬p ∣ N := by
      intro hd
      have hodd : p ∉ oddP ν := fun hm => hbad p hm hd
      have hpp : p ∈ PP ν w := (mem_union.mp hp).resolve_left hodd
      obtain ⟨hI,hprime,hdiv⟩ := mem_filter.mp hpp
      have hw : (p:ℝ) ≤ w := by
        have hw0 : 0 ≤ w := le_trans (by norm_num) (Nat.floor_pos.mp
          (lt_of_lt_of_le hprime.pos (mem_Icc.mp hI).2))
        exact (Nat.le_floor_iff hw0).mp (mem_Icc.mp hI).2
      exact hpnot (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hd,hN⟩,hw,hdiv⟩)
    simp [hd]
  · rw [if_neg hbad, mul_zero]
    push_neg at hbad
    obtain ⟨p,hp,hd⟩ := hbad
    apply prod_eq_zero (mem_union_left _ hp)
    have hdiv := Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
    simp [hd,cw,hdiv]
end ConvWeight1458
