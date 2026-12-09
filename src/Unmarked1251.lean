import WeightedPlan

namespace Sol1251Unmarked
open Finset

theorem mask_mult (F : ℕ → ℝ) (M : ℕ) (hF : Trunc.MultNN F) :
    Trunc.MultNN (fun n => if Nat.Coprime n M then F n else 0) := by
  classical
  refine ⟨by simp [hF.1], ?_, ?_⟩
  · intro m n hmn
    dsimp only
    by_cases hm : Nat.Coprime m M
    · by_cases hn : Nat.Coprime n M
      · rw [if_pos (hm.mul_left hn), if_pos hm, if_pos hn]
        exact hF.2.1 m n hmn
      · have hmnM : ¬ Nat.Coprime (m*n) M := by
          intro hc
          exact hn (Nat.coprime_mul_iff_left.mp hc).2
        rw [if_neg hmnM, if_pos hm, if_neg hn, mul_zero]
    · have hmnM : ¬ Nat.Coprime (m*n) M := by
        intro hc
        exact hm (Nat.coprime_mul_iff_left.mp hc).1
      rw [if_neg hmnM, if_neg hm, zero_mul]
  · intro n
    dsimp only
    split_ifs
    · exact hF.2.2 n
    · exact le_rfl

theorem prime_mask (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (q : ℕ) (hq : q.Prime) :
    Nat.Coprime q (∏ p ∈ P, p) ↔ q ∉ P := by
  classical
  constructor
  · intro hc hqP
    exact hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) (dvd_prod_of_mem _ hqP))
  · intro hn
    apply Nat.Coprime.prod_right
    intro p hp
    apply (Nat.coprime_primes hq (hP p hp)).mpr
    intro he
    exact hn (he ▸ hp)

theorem exponent_eq (F : ℕ → ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : ℝ) :
    (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
      (if Nat.Coprime q (∏ p ∈ P, p) then F q else 0) / (q : ℝ)) =
      (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) -
        ∑ q ∈ (Icc 1 ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ q ∈ P), F q / (q : ℝ) := by
  classical
  simp only [sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  by_cases hp : q.Prime
  · by_cases h : q ∈ P <;> simp [hp, prime_mask P hP q hp, h]
  · simp [hp]

theorem main : WPlan.UnmarkedW := by
  classical
  intro hBrun hDC C fa ν hC hfa
  obtain ⟨A1, A2, hA1, hA2, hClass⟩ := hDC C hC
  obtain ⟨K, x0, hBound⟩ := hBrun A1 A2 fa ν hA1 hA2 hfa
  refine ⟨K, x0, ?_⟩
  intro x hx F P w hF hDom hP hw hwx
  have hm := mask_mult F (∏ p ∈ P, p) hF
  have hd : ∀ n : ℕ, 1 ≤ n →
      (if Nat.Coprime n (∏ p ∈ P, p) then F n else 0) ≤ (TypeI.tau C n : ℝ) := by
    intro n hn
    split_ifs
    · exact hDom n hn
    · positivity
  have hb := hBound x hx _ w (hClass _ hm hd) hw hwx
  rw [exponent_eq F P hP x] at hb
  exact hb

end Sol1251Unmarked
