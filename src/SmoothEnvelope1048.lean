import Mathlib

namespace MuPrice1048

open Finset

noncomputable def invSqrtHom : ℕ →* ℝ where
  toFun n := (Real.sqrt n)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), mul_comm]

theorem invSqrtHom_nonneg (n : ℕ) : 0 ≤ invSqrtHom n := by
  change 0 ≤ (Real.sqrt n)⁻¹
  positivity

theorem invSqrtHom_prime_lt_one {p : ℕ} (hp : p.Prime) : ‖invSqrtHom p‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (invSqrtHom_nonneg p)]
  change (Real.sqrt p)⁻¹ < 1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : 1 < Real.sqrt p := by
    have hsq := Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    have hsn := Real.sqrt_nonneg (p : ℝ)
    nlinarith
  exact (inv_lt_one₀ (by positivity)).mpr hs

theorem invSqrt_geometric_le_prime_sq {p : ℕ} (hp : p.Prime) :
    (1 - invSqrtHom p)⁻¹ ≤ (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs := Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
  have hsn := Real.sqrt_nonneg (p : ℝ)
  have hsl : (4 / 3 : ℝ) ≤ Real.sqrt p := by nlinarith
  have hspos : 0 < Real.sqrt p := by linarith
  have hi : invSqrtHom p ≤ (3 / 4 : ℝ) := by
    change (Real.sqrt p)⁻¹ ≤ 3 / 4
    exact (inv_le_iff_one_le_mul₀ hspos).mpr (by linarith)
  have hd : (1 / 4 : ℝ) ≤ 1 - invSqrtHom p := by linarith
  calc
    _ ≤ (1 / 4 : ℝ)⁻¹ := by
      apply (inv_le_inv₀ (by linarith : 0 < 1 - invSqrtHom p)
        (by norm_num : (0 : ℝ) < 1 / 4)).mpr
      exact hd
    _ = 4 := by norm_num
    _ ≤ (p : ℝ) ^ 2 := by nlinarith

theorem smooth_invSqrt_hasSum (q : ℕ) :
    HasSum (fun d : Nat.factoredNumbers q.primeFactors => invSqrtHom d)
      (∏ p ∈ q.primeFactors, (1 - invSqrtHom p)⁻¹) := by
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    invSqrtHom_prime_lt_one q.primeFactors).2
  have hfilter : q.primeFactors.filter Nat.Prime = q.primeFactors := by
    exact filter_eq_self.mpr (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  simpa only [hfilter] using h

theorem smooth_invSqrt_product_le {q : ℕ} (hq : 0 < q) :
    (∏ p ∈ q.primeFactors, (1 - invSqrtHom p)⁻¹) ≤ (q : ℝ) ^ 2 := by
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ 2 := by
      apply prod_le_prod₀
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr
          (le_trans (le_abs_self _) (invSqrtHom_prime_lt_one (Nat.mem_primeFactors.mp hp).1).le))
      · intro p hp
        exact invSqrt_geometric_le_prime_sq (Nat.mem_primeFactors.mp hp).1
    _ = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ 2 := by
      rw [prod_pow]
      push_cast
      rfl
    _ ≤ (q : ℝ) ^ 2 := by
      have hrad : (∏ p ∈ q.primeFactors, p : ℕ) ≤ q :=
        Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
      have hradR : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ q := by exact_mod_cast hrad
      gcongr

theorem finite_smooth_invSqrt_bound {q : ℕ} (hq : 0 < q)
    (s : Finset (Nat.factoredNumbers q.primeFactors)) :
    ∑ d ∈ s, invSqrtHom d ≤ (q : ℝ) ^ 2 := by
  exact (sum_le_hasSum s (fun d hd => invSqrtHom_nonneg d)
    (smooth_invSqrt_hasSum q)).trans (smooth_invSqrt_product_le hq)

theorem reciprocal_eq_invSqrt_sq (d : ℕ) :
    (d : ℝ)⁻¹ = invSqrtHom d * invSqrtHom d := by
  change (d : ℝ)⁻¹ = (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹
  rw [← mul_inv_rev, Real.mul_self_sqrt (Nat.cast_nonneg d)]

theorem finite_smooth_reciprocal_bound {q : ℕ} (hq : 0 < q)
    (s : Finset (Nat.factoredNumbers q.primeFactors)) :
    ∑ d ∈ s, ((d : ℕ) : ℝ)⁻¹ ≤ (q : ℝ) ^ 2 := by
  refine (sum_le_sum (fun d hd => ?_)).trans (finite_smooth_invSqrt_bound hq s)
  have hd1 : (1 : ℝ) ≤ (d : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr d.property.1
  have hs := Real.sq_sqrt (Nat.cast_nonneg (d : ℕ) : (0 : ℝ) ≤ (d : ℕ))
  have hsn := Real.sqrt_nonneg ((d : ℕ) : ℝ)
  have hsl : 1 ≤ Real.sqrt (d : ℕ) := by nlinarith
  have hi : invSqrtHom (d : ℕ) ≤ 1 := by
    change (Real.sqrt (d : ℕ))⁻¹ ≤ 1
    exact (inv_le_one₀ (by positivity)).mpr hsl
  rw [reciprocal_eq_invSqrt_sq]
  simpa using mul_le_mul_of_nonneg_right hi (invSqrtHom_nonneg (d : ℕ))

theorem finite_smooth_tail_bound {q : ℕ} (hq : 0 < q)
    (s : Finset (Nat.factoredNumbers q.primeFactors)) {Y : ℝ} (hY : 0 < Y)
    (hs : ∀ d ∈ s, Y ≤ (d : ℕ)) :
    ∑ d ∈ s, ((d : ℕ) : ℝ)⁻¹ ≤ (Real.sqrt Y)⁻¹ * (q : ℝ) ^ 2 := by
  have hsp : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  calc
    _ ≤ ∑ d ∈ s, (Real.sqrt Y)⁻¹ * invSqrtHom (d : ℕ) := by
      apply sum_le_sum
      intro d hd
      have hdpos : (0 : ℝ) < (d : ℕ) := lt_of_lt_of_le hY (hs d hd)
      have hdp : 0 < Real.sqrt (d : ℕ) := Real.sqrt_pos.mpr hdpos
      have hle : invSqrtHom (d : ℕ) ≤ (Real.sqrt Y)⁻¹ := by
        change (Real.sqrt (d : ℕ))⁻¹ ≤ (Real.sqrt Y)⁻¹
        exact (inv_le_inv₀ hdp hsp).mpr (Real.sqrt_le_sqrt (hs d hd))
      rw [reciprocal_eq_invSqrt_sq]
      exact mul_le_mul_of_nonneg_right hle (invSqrtHom_nonneg (d : ℕ))
    _ = (Real.sqrt Y)⁻¹ * ∑ d ∈ s, invSqrtHom (d : ℕ) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_smooth_invSqrt_bound hq s)
      (inv_nonneg.mpr hsp.le)

end MuPrice1048
