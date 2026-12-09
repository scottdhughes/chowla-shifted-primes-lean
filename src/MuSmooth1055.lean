import Mathlib

/-! Local check , not submitted: for q ≥ 1 and any finite set of positive integers all of whose
prime factors divide q, ∑ 1/d ≤ q. This is the sharper head that lets n40's chain fit TwoPlan.MuCharBody's q². -/

namespace MuSmooth1055

open Finset

noncomputable def invHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [Nat.cast_mul, mul_comm]

theorem invHom_nonneg (n : ℕ) : 0 ≤ invHom n := by
  change 0 ≤ (n : ℝ)⁻¹
  positivity

theorem invHom_prime_lt_one {p : ℕ} (hp : p.Prime) : ‖invHom p‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (invHom_nonneg p)]
  change (p : ℝ)⁻¹ < 1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact (inv_lt_one₀ (by positivity)).mpr hp1

theorem geometric_le_prime {p : ℕ} (hp : p.Prime) : (1 - invHom p)⁻¹ ≤ (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < p := by linarith
  have hi : invHom p ≤ (1 / 2 : ℝ) := by
    change (p : ℝ)⁻¹ ≤ 1 / 2
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith
  have hd : (1 / 2 : ℝ) ≤ 1 - invHom p := by linarith
  calc
    _ ≤ (1 / 2 : ℝ)⁻¹ :=
      (inv_le_inv₀ (by linarith : 0 < 1 - invHom p) (by norm_num : (0 : ℝ) < 1 / 2)).mpr hd
    _ = 2 := by norm_num
    _ ≤ (p : ℝ) := hp2

theorem smooth_inv_hasSum (q : ℕ) :
    HasSum (fun d : Nat.factoredNumbers q.primeFactors => invHom d)
      (∏ p ∈ q.primeFactors, (1 - invHom p)⁻¹) := by
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    invHom_prime_lt_one q.primeFactors).2
  have hfilter : q.primeFactors.filter Nat.Prime = q.primeFactors :=
    filter_eq_self.mpr (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  simpa only [hfilter] using h

theorem smooth_inv_product_le {q : ℕ} (hq : 0 < q) :
    (∏ p ∈ q.primeFactors, (1 - invHom p)⁻¹) ≤ (q : ℝ) := by
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := by
      apply prod_le_prod₀
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr
          (le_trans (le_abs_self _) (invHom_prime_lt_one (Nat.mem_primeFactors.mp hp).1).le))
      · intro p hp
        exact geometric_le_prime (Nat.mem_primeFactors.mp hp).1
    _ = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)

theorem finite_smooth_reciprocal_le {q : ℕ} (hq : 0 < q)
    (s : Finset (Nat.factoredNumbers q.primeFactors)) :
    ∑ d ∈ s, ((d : ℕ) : ℝ)⁻¹ ≤ (q : ℝ) := by
  have h := (sum_le_hasSum s (fun d _ => invHom_nonneg d) (smooth_inv_hasSum q)).trans
    (smooth_inv_product_le hq)
  exact h

end MuSmooth1055