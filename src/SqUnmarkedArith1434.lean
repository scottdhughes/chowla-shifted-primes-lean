import SqModelPlan
import OwnerSqPins
import SqUnmarkedCert1434

namespace SqUnmarked1434
open Finset
open Classical

noncomputable def a (ν : ℤ) (w : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1
noncomputable def H (ν : ℤ) (w : ℝ) (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, a ν w p
noncomputable def F (ν : ℤ) (w : ℝ) (n : ℕ) : ℝ := Sq.b n * H ν w n
noncomputable def B (ν : ℤ) : ℝ := ∏ p ∈ (2 * ν.natAbs).primeFactors, (p : ℝ) / ((p : ℝ) - 1)

lemma eligible (ν : ℤ) (w : ℝ) (p : ℕ) (hp : p.Prime)
    (he : (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs) : (3 : ℝ) ≤ p := by
  have hne : p ≠ 2 := by rintro rfl; exact he.2 (dvd_mul_right 2 _)
  have : 3 ≤ p := by have := hp.two_le; omega
  exact_mod_cast this

lemma a_bounds (ν : ℤ) (w : ℝ) (p : ℕ) (hp : p.Prime) : 1 ≤ a ν w p ∧ a ν w p ≤ 2 := by
  unfold a
  split_ifs with he
  · have h3 := eligible ν w p hp he
    constructor <;> ((first | rw [le_div_iff₀ (by linarith)] | rw [div_le_iff₀ (by linarith)]); linarith)
  · norm_num

lemma H_nonneg (ν : ℤ) (w : ℝ) (n : ℕ) : 0 ≤ H ν w n :=
  prod_nonneg (fun p hp => le_trans zero_le_one (a_bounds ν w p (Nat.prime_of_mem_primeFactors hp)).1)
lemma H_one_le (ν : ℤ) (w : ℝ) (n : ℕ) : 1 ≤ H ν w n :=
  one_le_prod₀ (fun p hp => (a_bounds ν w p (Nat.prime_of_mem_primeFactors hp)).1)
lemma H_eq (ν : ℤ) (w : ℝ) (n : ℕ) : H ν w n =
    ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs),
      (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  simp only [H, a, prod_filter]

lemma H_mult (ν : ℤ) (w : ℝ) (m n : ℕ) (hc : Nat.Coprime m n) :
    H ν w (m * n) = H ν w m * H ν w n := by
  unfold H
  rw [hc.primeFactors_mul, prod_union hc.disjoint_primeFactors]

lemma F_mult (ν : ℤ) (w : ℝ) : Trunc.MultNN (F ν w) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [F, H, OwnerSqPins.multPin.1]
  · intro m n hc
    simp only [F, H_mult ν w m n hc, OwnerSqPins.multPin.2.1 m n hc]
    ring
  · intro n; exact mul_nonneg (OwnerSqPins.b_nonneg n) (H_nonneg ν w n)

lemma b_le_F (ν : ℤ) (w : ℝ) (n : ℕ) : Sq.b n ≤ F ν w n := by
  exact le_mul_of_one_le_right (OwnerSqPins.b_nonneg n) (H_one_le ν w n)

lemma tau_two (n : ℕ) : TypeI.tau 2 n = n.divisors.card := by
  change (ArithmeticFunction.zeta ^ (1 + 1) : ArithmeticFunction ℕ) n = _
  rw [pow_succ, ArithmeticFunction.mul_zeta_apply, card_eq_sum_ones]
  apply sum_congr rfl
  intro d hd
  simp [ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne']

lemma F_le_tau (ν : ℤ) (w : ℝ) (n : ℕ) (hn : 1 ≤ n) : F ν w n ≤ (TypeI.tau 2 n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  rw [tau_two, Nat.card_divisors hn0, Nat.cast_prod]
  calc F ν w n ≤ H ν w n := mul_le_of_le_one_left (H_nonneg ν w n) (OwnerSqPins.lePin n)
    _ ≤ ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
      apply prod_le_prod₀
      · intro p hp; exact le_trans zero_le_one (a_bounds ν w p (Nat.prime_of_mem_primeFactors hp)).1
      · intro p hp
        have hf : 1 ≤ n.factorization p := by
          have : p ∈ n.factorization.support := by simpa only [Nat.support_factorization] using hp
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp this)
        have hf' : (2 : ℝ) ≤ ((n.factorization p + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n.factorization p + 1 by omega)
        exact (a_bounds ν w p (Nat.prime_of_mem_primeFactors hp)).2.trans hf'

lemma F_prime (ν : ℤ) (w : ℝ) (p : ℕ) (hp : p.Prime) : F ν w p = Sq.b p * a ν w p := by
  simp [F, H, hp.primeFactors]

lemma vw_one_nonneg (ν : ℤ) (w : ℝ) : 0 ≤ SqModel.vw ν w 1 := by
  apply mul_nonneg
  · unfold Rough.cZ
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    exact div_nonneg (by linarith) (by linarith)
  · apply prod_nonneg
    intro p hp
    obtain ⟨hp, hM, _⟩ := (mem_filter.mp hp).2
    have h3 := eligible ν w p hp ⟨by exact (Nat.le_floor_iff' hp.ne_zero).1 (mem_Icc.mp (mem_filter.mp ‹_›).1).2, hM⟩
    have : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith

lemma B_one_le (ν : ℤ) : 1 ≤ B ν := by
  apply one_le_prod₀
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma vw_one_le (ν : ℤ) (hν : ν ≠ 0) (w : ℝ) : SqModel.vw ν w 1 ≤ B ν := by
  let P := (Icc 1 ⌊w⌋₊).filter Nat.Prime
  have hM0 : 2 * ν.natAbs ≠ 0 := mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hν)
  have hs : (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ 1) =
      P.filter (fun p => ¬ p ∣ 2 * ν.natAbs) := by
    ext p
    simp only [P, mem_filter]
    constructor
    · rintro ⟨h, hp, hM, _⟩; exact ⟨⟨h, hp⟩, hM⟩
    · rintro ⟨⟨h, hp⟩, hM⟩
      exact ⟨h, hp, hM, fun hd => hp.ne_one (Nat.dvd_one.mp hd)⟩
  rw [SqModel.vw, hs, prod_filter]
  change (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) * _ ≤ _
  rw [← prod_mul_distrib]
  calc
    _ ≤ (∏ p ∈ P, (if p ∣ 2 * ν.natAbs then (p : ℝ) / ((p : ℝ) - 1) else 1)) := by
      apply prod_le_prod₀
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
        apply mul_nonneg (div_nonneg (by linarith) (by linarith))
        have hr : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        split_ifs <;> linarith
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
        by_cases hd : p ∣ 2 * ν.natAbs
        · simp [hd]
        · simp only [hd, not_false_eq_true, ite_true, ite_false]
          have hid : (p : ℝ) / ((p : ℝ) - 1) * (1 - 1 / ((p : ℝ) - 1)) =
              1 - 1 / ((p : ℝ) - 1)^2 := by
            exact SqUnmarkedCert1434.combined _ (by linarith)
          rw [hid]
          have : 0 ≤ 1 / ((p : ℝ) - 1)^2 := by positivity
          linarith
    _ = (∏ p ∈ P.filter (fun p => p ∣ 2 * ν.natAbs), (p : ℝ) / ((p : ℝ) - 1)) := (prod_filter _ _).symm
    _ ≤ B ν := by
      apply prod_le_prod_of_subset_of_one_le₀
      · intro p hp
        obtain ⟨hpP, hd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpP).2, hd, hM0⟩
      · intro p hp
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.two_le
        exact div_nonneg (by linarith) (by linarith)
      · intro p hp _
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        rw [le_div_iff₀ (by linarith)]
        linarith

end SqUnmarked1434
