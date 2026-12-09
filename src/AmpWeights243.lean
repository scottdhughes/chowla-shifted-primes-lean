import AmpStmt
import AmpQuotients243

open scoped BigOperators

namespace Amp

variable {N : ℕ} {bands : Fin N → Finset ℕ} {T : Finset (Fin N)}

lemma rho_nonnegative (n : ℕ) : 0 ≤ rho bands T n := by
  unfold rho
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro i hi
    positivity
  · apply Finset.prod_nonneg
    intro j hj
    split_ifs <;> norm_num

lemma forbidden_nonnegative (n : ℕ) :
    0 ≤ ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
  apply Finset.prod_nonneg
  intro j hj
  split_ifs <;> norm_num

lemma forbidden_le_one (n : ℕ) :
    (∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0) ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro j hj
    split_ifs <;> norm_num
  · intro j hj
    split_ifs <;> norm_num

lemma forbidden_quotient (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) :
    (∏ j ∈ before T, if omega bands j (n / a) = 0 then (1 : ℚ) else 0) =
    ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [omega_quotient_outside hp hb ha (Finset.mem_filter.mp hj).2.1]

lemma rho_quotient_upper (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) :
    rho bands T (n / a) ≤
      (∏ i ∈ T, (omega bands i n : ℚ)⁻¹) *
      ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
  unfold rho
  rw [forbidden_quotient hp hb ha]
  apply mul_le_mul_of_nonneg_right _ (forbidden_nonnegative _)
  apply Finset.prod_le_prod₀
  · intro i hi
    positivity
  · intro i hi
    apply inv_anti₀
    · have h := omega_positive_of_selected hp hb ha hi
      exact_mod_cast (show 0 < omega bands i n by omega)
    · exact_mod_cast omega_quotient_lower hp hb ha hi

lemma rho_quotient_value (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) (hs : NoSelectedSquare bands T n) :
    rho bands T (n / a) =
      (∏ i ∈ T, (omega bands i n : ℚ)⁻¹) *
      ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
  unfold rho
  rw [forbidden_quotient hp hb ha]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  exact_mod_cast (omega_quotient_exact hp hb ha hs hi).symm

lemma selectedDivisors_empty_of_zero (hp : PrimeBands bands) (hb : DisjointBands bands)
    {n : ℕ} {i : Fin N} (hi : i ∈ T) (hz : omega bands i n = 0) :
    selectedDivisors bands T n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := omega_positive_of_selected hp hb ha hi
  omega

lemma F_zero_of_zero {n : ℕ} {i : Fin N} (hi : i ∈ T) (hz : omega bands i n = 0) :
    F bands T n = 0 := by
  unfold F
  have hprod : (∏ j ∈ T, if 1 ≤ omega bands j n then (1 : ℚ) else 0) = 0 := by
    apply Finset.prod_eq_zero_iff.mpr
    exact ⟨i, hi, by simp [hz]⟩
  rw [hprod, zero_mul]

lemma F_value_of_positive {n : ℕ} (hm : ∀ i ∈ T, 1 ≤ omega bands i n) :
    F bands T n = ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
  unfold F
  have hprod : (∏ i ∈ T, if 1 ≤ omega bands i n then (1 : ℚ) else 0) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp [hm i hi]
  rw [hprod, one_mul]

lemma count_inverse_cancel (hp : PrimeBands bands) (hb : DisjointBands bands)
    {n : ℕ} (hm : ∀ i ∈ T, 1 ≤ omega bands i n) :
    ((selectedDivisors bands T n).card : ℚ) * (∏ i ∈ T, (omega bands i n : ℚ)⁻¹) = 1 := by
  rw [card_selectedDivisors hp hb, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  apply mul_inv_cancel₀
  exact_mod_cast (show omega bands i n ≠ 0 by have h := hm i hi; omega)

end Amp
