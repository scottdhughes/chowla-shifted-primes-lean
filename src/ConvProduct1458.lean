import ConvBasics1458
namespace ConvProduct1458
open SqEvalPlan ConvBasics1458 Finset

theorem prime_prod_dvd {S : Finset ℕ} {N : ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hd : ∀ p ∈ S, p ^ ep p ∣ N) : (∏ p ∈ S, p ^ ep p) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hnot ih =>
    have hp' := hp p (mem_insert_self p S)
    have hpS : ∀ q ∈ S, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    rw [prod_insert hnot]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro q hq
      exact Nat.coprime_pow_primes _ _ hp' (hpS q hq) (fun e => hnot (e.symm ▸ hq))
    · exact hd p (mem_insert_self p S)
    · exact ih hpS (fun q hq => hd q (mem_insert_of_mem hq))

theorem atom_dvd {ν : ℤ} {w : ℝ} {S : Finset ℕ} (hS : S ⊆ Qset ν w)
    (a N : ℕ) (hN : N ≠ 0) (hb : Sq.IsTwoSq N) :
    atomM a S ∣ N ↔ 2 ^ a ∣ N ∧ ∀ p ∈ S, p ∣ N := by
  constructor
  · intro hd
    refine ⟨(dvd_mul_right _ _).trans hd, ?_⟩
    intro p hp
    apply (ep_dvd (q_prime (hS hp)) hN hb).mp
    exact ((dvd_prod_of_mem (fun p => p ^ ep p) hp).trans (dvd_mul_left _ _)).trans hd
  · rintro ⟨h2, hps⟩
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro p hp
      exact Nat.coprime_pow_primes _ _ Nat.prime_two (q_prime (hS hp))
        (Ne.symm (q_ne_two (hS hp)))
    · exact h2
    · exact prime_prod_dvd (fun p hp => q_prime (hS hp))
        (fun p hp => (ep_dvd (q_prime (hS hp)) hN hb).mpr (hps p hp))

theorem prod_cond (ν : ℤ) (S : Finset ℕ) (N : ℕ) :
    (∏ p ∈ S, if p ∣ N then cw ν p else 0) =
      if ∀ p ∈ S, p ∣ N then ∏ p ∈ S, cw ν p else 0 := by
  classical
  by_cases h : ∀ p ∈ S, p ∣ N
  · rw [if_pos h]; exact prod_congr rfl (fun p hp => if_pos (h p hp))
  · rw [if_neg h]
    push_neg at h
    obtain ⟨p,hp,hd⟩ := h
    exact prod_eq_zero hp (if_neg hd)

theorem atom_term (ν : ℤ) (w : ℝ) (a N : ℕ) {S : Finset ℕ}
    (hS : S ⊆ Qset ν w) (hN : N ≠ 0) :
    (if atomM a S ∣ N then atomW ν a S * Sq.b (N / atomM a S) else 0) =
    Sq.b N * eps2 ν a * (if 2 ^ a ∣ N then 1 else 0) *
      ∏ p ∈ S, if p ∣ N then cw ν p else 0 := by
  classical
  by_cases hb : Sq.IsTwoSq N
  · rw [OwnerSqPins.b_of hb, one_mul, prod_cond]
    by_cases hd : atomM a S ∣ N
    · rw [if_pos hd, b_div_atom hS a N hN hd, OwnerSqPins.b_of hb]
      obtain ⟨h2,hp⟩ := (atom_dvd hS a N hN hb).mp hd
      rw [if_pos h2, if_pos hp]
      simp [atomW]
    · rw [if_neg hd]
      have hd' := mt (atom_dvd hS a N hN hb).mpr hd
      by_cases h2 : 2^a ∣ N
      · have hp : ¬∀ p ∈ S, p ∣ N := fun h => hd' ⟨h2,h⟩
        simp [h2,hp]
      · simp [h2]
  · rw [OwnerSqPins.b_of_not hb, zero_mul, zero_mul, zero_mul]
    split_ifs with hd
    · rw [b_div_atom hS a N hN hd, OwnerSqPins.b_of_not hb, mul_zero]
    · rfl

theorem atom_sum (ν : ℤ) (w : ℝ) (N : ℕ) (hN : N ≠ 0) :
    (∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
      if atomM a S ∣ N then atomW ν a S * Sq.b (N / atomM a S) else 0) =
    Sq.b N * (∑ a ∈ range 2, eps2 ν a * (if 2 ^ a ∣ N then 1 else 0)) *
      ∏ p ∈ Qset ν w, (1 + if p ∣ N then cw ν p else 0) := by
  classical
  calc
    _ = ∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
        Sq.b N * eps2 ν a * (if 2 ^ a ∣ N then 1 else 0) *
          ∏ p ∈ S, if p ∣ N then cw ν p else 0 := by
      apply sum_congr rfl; intro a ha
      apply sum_congr rfl; intro S hS
      exact atom_term ν w a N (mem_powerset.mp hS) hN
    _ = _ := by
      simp_rw [← mul_sum, ← prod_one_add]
      rw [← sum_mul]
      congr 1
      simp_rw [mul_assoc, ← mul_sum]

end ConvProduct1458
