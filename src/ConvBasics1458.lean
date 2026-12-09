import SqEvalPlan
import OwnerSqPins

namespace ConvBasics1458
open SqEvalPlan Finset

theorem ep_pos (p : ℕ) : 0 < ep p := by unfold ep; split <;> omega

theorem q_prime {ν : ℤ} {w : ℝ} {p : ℕ} (h : p ∈ Qset ν w) : p.Prime := by
  rcases mem_union.mp h with h | h
  · exact Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  · exact (mem_filter.mp h).2.1

theorem q_ne_two {ν : ℤ} {w : ℝ} {p : ℕ} (h : p ∈ Qset ν w) : p ≠ 2 := by
  rcases mem_union.mp h with h | h
  · exact (mem_filter.mp h).2
  · intro e; subst p; exact (mem_filter.mp h).2.2 (dvd_mul_right 2 ν.natAbs)

theorem even_val {n p : ℕ} (hn : Sq.IsTwoSq n) (hp : p.Prime) (h3 : p % 4 = 3) :
    Even (padicValNat p n) := by
  by_cases h0 : n = 0
  · simp [h0]
  by_cases hd : p ∣ n
  · exact (OwnerSqPins.isTwoSq_iff n).mp hn p (Nat.mem_primeFactors.mpr ⟨hp, hd, h0⟩) h3
  · rw [padicValNat.eq_zero_of_not_dvd hd]; exact Even.zero

theorem good_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hs : Sq.IsTwoSq m) :
    Sq.IsTwoSq (m * n) ↔ Sq.IsTwoSq n := by
  constructor
  · intro h
    apply (OwnerSqPins.isTwoSq_iff n).mpr
    intro p hp h3
    have hp' := Nat.prime_of_mem_primeFactors hp
    haveI : Fact p.Prime := ⟨hp'⟩
    have he := even_val h hp' h3
    rw [padicValNat.mul hm hn] at he
    have hem := even_val hs hp' h3
    simpa [Nat.even_add, hem] using he
  · intro h
    apply (OwnerSqPins.isTwoSq_iff (m * n)).mpr
    intro p hp h3
    have hp' := Nat.prime_of_mem_primeFactors hp
    haveI : Fact p.Prime := ⟨hp'⟩
    rw [padicValNat.mul hm hn]
    exact (even_val hs hp' h3).add (even_val h hp' h3)

theorem b_mul_good {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hs : Sq.IsTwoSq m) :
    Sq.b (m * n) = Sq.b n := by
  classical
  simp only [Sq.b, good_mul hm hn hs]

theorem ep_good {p : ℕ} (hp : p.Prime) : Sq.IsTwoSq (p ^ ep p) := by
  apply (OwnerSqPins.isTwoSq_prime_pow p (ep p) hp).mpr
  intro h3; simp [ep, h3]

theorem prod_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < ∏ p ∈ S, p ^ ep p := by
  exact Finset.prod_pos (fun p hp => pow_pos (hS p hp).pos _)

theorem prod_good {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Sq.IsTwoSq (∏ p ∈ S, p ^ ep p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 0, by norm_num⟩
  | @insert p S hp ih =>
    have hp' := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [prod_insert hp]
    exact (good_mul (pow_ne_zero _ hp'.ne_zero) (prod_pos hS').ne' (ep_good hp')).mpr (ih hS')

theorem atom_pos {ν : ℤ} {w : ℝ} {S : Finset ℕ} (hS : S ⊆ Qset ν w) (a : ℕ) :
    0 < atomM a S := by
  exact Nat.mul_pos (pow_pos (by decide) _) (prod_pos (fun p hp => q_prime (hS hp)))

theorem atom_good {ν : ℤ} {w : ℝ} {S : Finset ℕ} (hS : S ⊆ Qset ν w) (a : ℕ) :
    Sq.IsTwoSq (atomM a S) := by
  have hS' : ∀ p ∈ S, p.Prime := fun p hp => q_prime (hS hp)
  exact (good_mul (pow_ne_zero _ (by decide)) (prod_pos hS').ne'
    ((OwnerSqPins.isTwoSq_prime_pow 2 a Nat.prime_two).mpr (by norm_num))).mpr (prod_good hS')

theorem b_div_atom {ν : ℤ} {w : ℝ} {S : Finset ℕ} (hS : S ⊆ Qset ν w)
    (a N : ℕ) (hN : N ≠ 0) (hd : atomM a S ∣ N) : Sq.b (N / atomM a S) = Sq.b N := by
  have hm := (atom_pos hS a).ne'
  have hn : N / atomM a S ≠ 0 := by
    intro h; have := Nat.mul_div_cancel' hd; rw [h, mul_zero] at this; exact hN this.symm
  have h := b_mul_good hm hn (atom_good hS a)
  rw [Nat.mul_div_cancel' hd] at h
  exact h.symm
  
theorem ep_dvd {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hb : Sq.IsTwoSq N) :
    p ^ ep p ∣ N ↔ p ∣ N := by
  constructor
  · intro h; exact (dvd_pow_self p (ep_pos p).ne').trans h
  · intro hd
    by_cases h3 : p % 4 = 3
    · haveI : Fact p.Prime := ⟨hp⟩
      have he := even_val hb hp h3
      have hv : 1 ≤ padicValNat p N := (padicValNat_dvd_iff_le hN).mp (by simpa using hd)
      rw [ep, if_pos h3, padicValNat_dvd_iff_le hN]
      rcases he with ⟨k, hk⟩; omega
    · simpa [ep, h3] using hd

end ConvBasics1458
