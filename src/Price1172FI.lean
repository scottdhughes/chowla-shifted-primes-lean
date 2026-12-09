import ParPlan

/-!
# Price1172FI: local draft proof of `ParPlan.FourierInd`

Imports only the frozen `ParPlan` (sha256 409bfa24b8b6c542...). Fresh namespace `Price1172`; nothing from
`ParPlan` is restated. `e(x)` is written `Complex.exp (2 * π * I * x)`, exactly as in the frozen statement.

* `sum_exp_eq` : one-dimensional orthogonality, `∑_{s < M} e(s c / M) = M · 1_{M ∣ c}` for `0 < M`, `c : ℤ`.
* `fourierInd_mod` : the congruence form, for `0 < M` and ALL `a b : Fin d → ℤ`:
 `M^{-d} ∑_t e(-t·b/M) e(t·a/M) = 1` if `a ≡ b (mod M)` coordinatewise, `0` otherwise.
* `fourierInd` : `ParPlan.FourierInd` (the bound `|a_j - b_j| < M` turns the congruence into equality;
 the case `M = 0` is vacuous for `d ≥ 1` and trivial for `d = 0`).
-/

namespace Price1172

open Finset

/-- One-dimensional orthogonality: for `0 < M` and `c : ℤ`, `∑_{s < M} e(s c / M)` is `M` if `M ∣ c`
and `0` otherwise. -/
theorem sum_exp_eq (M : ℕ) (hM : 0 < M) (c : ℤ) :
    ∑ s : Fin M, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s : ℕ) : ℂ) * (c : ℂ) / (M : ℂ)) =
      if (M : ℤ) ∣ c then (M : ℂ) else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hζ : IsPrimitiveRoot (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ))) M :=
    Complex.isPrimitiveRoot_exp M hM.ne'
  have hterm : ∀ s : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (c : ℂ) / (M : ℂ)) =
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)) ^ c) ^ s := by
    intro s
    rw [← zpow_natCast, ← zpow_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
  rw [Fin.sum_univ_eq_sum_range
    (fun s : ℕ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (c : ℂ) / (M : ℂ))) M]
  simp_rw [hterm]
  split_ifs with hdvd
  · have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)) ^ c = 1 :=
      (hζ.zpow_eq_one_iff_dvd c).mpr hdvd
    simp [h1]
  · have hw1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)) ^ c ≠ 1 :=
      fun h => hdvd ((hζ.zpow_eq_one_iff_dvd c).mp h)
    have hwM : (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)) ^ c) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_mul]
      exact (hζ.zpow_eq_one_iff_dvd _).mpr (dvd_mul_left _ _)
    rw [geom_sum_eq hw1, hwM, sub_self, zero_div]

/-- The two products of the frozen statement combine into one product of `e(t_j (a_j - b_j) / M)`. -/
theorem prod_mul_prod_exp (d M : ℕ) (a b : Fin d → ℤ) (t : Fin d → Fin M) :
    (∏ j : Fin d, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((t j : ℕ) : ℂ) * (b j : ℂ) / (M : ℂ)))) *
        ∏ j : Fin d, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t j : ℕ) : ℂ) * (a j : ℂ) / (M : ℂ)) =
      ∏ j : Fin d,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t j : ℕ) : ℂ) * ((a j - b j : ℤ) : ℂ) / (M : ℂ)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The congruence form, for `0 < M` and all integer vectors `a`, `b`. -/
theorem fourierInd_mod (d M : ℕ) (hM : 0 < M) (a b : Fin d → ℤ) :
    ((M : ℂ) ^ d)⁻¹ * ∑ t : Fin d → Fin M,
        (∏ j : Fin d, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((t j : ℕ) : ℂ) * (b j : ℂ) / (M : ℂ)))) *
          ∏ j : Fin d, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t j : ℕ) : ℂ) * (a j : ℂ) / (M : ℂ)) =
      if ∀ j : Fin d, (M : ℤ) ∣ a j - b j then (1 : ℂ) else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp_rw [prod_mul_prod_exp d M a b]
  rw [← Fintype.prod_sum (fun (j : Fin d) (s : Fin M) =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s : ℕ) : ℂ) * ((a j - b j : ℤ) : ℂ) / (M : ℂ)))]
  simp_rw [sum_exp_eq M hM]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun j _ => ite_eq_left (h j)), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact inv_mul_cancel₀ (pow_ne_zero d hM0)
  · obtain ⟨j, hj⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero]

/-- `ParPlan.FourierInd`. -/
theorem fourierInd : ParPlan.FourierInd := by
  intro d M a b hab
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    cases d with
    | zero =>
      have hab' : a = b := Subsingleton.elim a b
      simp [hab']
    | succ d =>
      exact absurd (hab 0) (not_lt.mpr (abs_nonneg _))
  · rw [fourierInd_mod d M hM a b]
    have hiff : (∀ j : Fin d, (M : ℤ) ∣ a j - b j) ↔ a = b := by
      constructor
      · intro h
        funext j
        have h0 : a j - b j = 0 := Int.eq_zero_of_abs_lt_dvd (h j) (hab j)
        linarith
      · intro h j
        rw [h, sub_self]
        exact dvd_zero _
    simp only [hiff]

end Price1172
