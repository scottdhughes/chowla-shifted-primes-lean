import AmpStmt
import AmpWeights243

open scoped BigOperators

namespace Amp

lemma divisorSum_identity (N : ℕ) (bands : Fin N → Finset ℕ)
    (hp : PrimeBands bands) (hb : DisjointBands bands) (T : Finset (Fin N))
    (n : ℕ) (hs : NoSelectedSquare bands T n) :
    F bands T n = divisorSum bands T n := by
  by_cases hm : ∀ i ∈ T, 1 ≤ omega bands i n
  · rw [F_value_of_positive hm]
    unfold divisorSum
    rw [Finset.sum_congr rfl (fun a ha => rho_quotient_value hp hb ha hs)]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, count_inverse_cancel hp hb hm, one_mul]
  · push Not at hm
    obtain ⟨i, hi, hz⟩ := hm
    have hz' : omega bands i n = 0 := by omega
    rw [F_zero_of_zero hi hz']
    simp [divisorSum, selectedDivisors_empty_of_zero hp hb hi hz']

lemma absDivisorSum_bound (N : ℕ) (bands : Fin N → Finset ℕ)
    (hp : PrimeBands bands) (hb : DisjointBands bands) (T : Finset (Fin N)) (n : ℕ) :
    absDivisorSum bands T n ≤ (1 : ℚ) := by
  by_cases hm : ∀ i ∈ T, 1 ≤ omega bands i n
  · unfold absDivisorSum
    calc
      (∑ a ∈ selectedDivisors bands T n, |rho bands T (n / a)|) ≤
          ∑ _a ∈ selectedDivisors bands T n,
            (∏ i ∈ T, (omega bands i n : ℚ)⁻¹) *
            ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
        apply Finset.sum_le_sum
        intro a ha
        rw [abs_of_nonneg (rho_nonnegative _)]
        exact rho_quotient_upper hp hb ha
      _ = ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, count_inverse_cancel hp hb hm, one_mul]
      _ ≤ 1 := forbidden_le_one _
  · push Not at hm
    obtain ⟨i, hi, hz⟩ := hm
    have hz' : omega bands i n = 0 := by omega
    simp [absDivisorSum, selectedDivisors_empty_of_zero hp hb hi hz']

theorem partII243 : Amp.PartII := by
  intro N bands hp hb K hK T hT n hs
  exact divisorSum_identity N bands hp hb T n hs

theorem partIII243 : Amp.PartIII := by
  intro N bands hp hb K hK T hT n
  exact absDivisorSum_bound N bands hp hb T n

end Amp
