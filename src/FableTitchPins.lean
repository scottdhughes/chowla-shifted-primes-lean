import TitchDefs
import OwnerTitch
import OwnerTitch2

/-!
# `Titch.PositivePin` and `Titch.TitchConst` (DkRes)

`PositivePin`: at `s = 1` every local factor of `A_{k,h}` is a positive real number (for `k ≥ 1`); the
deviations `‖factor − 1‖` are summable (`OwnerTitch.multPin` at `s = 1`), so the real logarithms are summable
(`Real.summable_log_one_add_of_summable`) and the real product is `exp (∑ log) > 0`
(`Real.rexp_tsum_eq_tprod`). The complex product is the image of the real one under the continuous ring
hom `ℝ → ℂ` (`Multipliable.map_tprod`).

`TitchConst`: at `k = 2`, `s = 1` the factor at a prime `q` equals
`(1 − q^{−2})^{−1} (1 − q^{−3})^{−1} (1 − q^{−6})` times `(q−1)²/(q²−q+1)` if `q ∣ h` and times `1` if not.
The first product has the value `ζ(2) ζ(3)/ζ(6)` by the Euler products
`riemannZeta_eulerProduct_hasProd` at `2, 3, 6` (and `ζ(6) ≠ 0`); the second has finite support.
-/

namespace FableTitchPins

open Finset Titch

/-! ## PositivePin -/

/-- The value at `s = 1` of the local factor, as a real number. -/
noncomputable def realFactor (k : ℕ) (h : ℤ) (q : ℕ) : ℝ :=
  if (q : ℤ) ∣ h then (q : ℝ) / ((q : ℝ) - 1) * (1 - (q : ℝ)⁻¹) ^ k
  else (q : ℝ) / ((q : ℝ) - 1) * (1 - (1 - (q : ℝ)⁻¹) ^ k / ((q : ℝ) - 1))

lemma locFactor_one_eq (k : ℕ) (h : ℤ) (q : ℕ) :
    locFactor k h q 1 = ((realFactor k h q : ℝ) : ℂ) := by
  unfold locFactor realFactor
  rw [Complex.cpow_neg_one]
  split_ifs <;> push_cast <;> rfl

lemma realFactor_pos (k : ℕ) (hk : 1 ≤ k) (h : ℤ) (q : ℕ) (hq : q.Prime) :
    0 < realFactor k h q := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqpos : (0 : ℝ) < q := by linarith
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hinv1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinv0 : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hqpos
  have hb0 : (0 : ℝ) < 1 - (q : ℝ)⁻¹ := by linarith
  have hb1 : 1 - (q : ℝ)⁻¹ < 1 := by linarith
  have hlead : (0 : ℝ) < (q : ℝ) / ((q : ℝ) - 1) := div_pos hqpos hq1
  unfold realFactor
  split_ifs with hd
  · exact mul_pos hlead (pow_pos hb0 k)
  · refine mul_pos hlead (sub_pos.mpr ?_)
    have hpow : (1 - (q : ℝ)⁻¹) ^ k < 1 := pow_lt_one₀ hb0.le hb1 (by omega)
    have hdiv : (1 - (q : ℝ)⁻¹) ^ k / ((q : ℝ) - 1) ≤ (1 - (q : ℝ)⁻¹) ^ k :=
      div_le_self (pow_nonneg hb0.le k) (by linarith)
    linarith

theorem positivePin : Titch.PositivePin := by
  intro k h hk hh
  set g : Nat.Primes → ℝ := fun q => realFactor k h (q : ℕ) with hg
  have hgpos : ∀ q : Nat.Primes, 0 < g q := fun q => realFactor_pos k hk h q q.prop
  have hloc : ∀ q : Nat.Primes, locFactor k h (q : ℕ) 1 = ((g q : ℝ) : ℂ) :=
    fun q => locFactor_one_eq k h q
  -- `MultPin` at `s = 1`: the deviations from `1` are summable.
  have hsum : Summable (fun q : Nat.Primes => ‖locFactor k h (q : ℕ) 1 - 1‖) :=
    (OwnerTitch.multPin k h 1 hh (by norm_num)).1
  have hsum' : Summable (fun q : Nat.Primes => g q - 1) := by
    apply Summable.of_norm
    refine hsum.congr (fun q => ?_)
    rw [hloc q, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  have hlog : Summable (fun q : Nat.Primes => Real.log (g q)) := by
    have := Real.summable_log_one_add_of_summable hsum'
    simpa using this
  have hmult : Multipliable g := Real.multipliable_of_summable_log hgpos hlog
  have hprod_pos : 0 < ∏' q, g q := by
    rw [← Real.rexp_tsum_eq_tprod hgpos hlog]; exact Real.exp_pos _
  have hA : A k h 1 = ((∏' q, g q : ℝ) : ℂ) := by
    have e1 : A k h 1 = ∏' q : Nat.Primes, Complex.ofRealHom (g q) := by
      unfold A; exact tprod_congr hloc
    rw [e1, ← hmult.map_tprod Complex.ofRealHom Complex.continuous_ofReal]
    rfl
  rw [hA]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hprod_pos⟩

/-! ## TitchConst -/

/-- A complex number written as the image of a nonzero real number is nonzero. -/
lemma ne_zero_of_eq_ofReal {z : ℂ} (r : ℝ) (hz : z = (r : ℂ)) (hr : r ≠ 0) : z ≠ 0 := by
  rw [hz]; exact_mod_cast hr

/-- The local identity at a prime not dividing `h` (`k = 2`, `s = 1`), with `x = q`. -/
lemma ident_ndvd (x : ℂ) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (h2 : x ^ 2 - 1 ≠ 0) (h3 : x ^ 3 - 1 ≠ 0)
    (h6 : x ^ 6 - 1 ≠ 0) :
    x / (x - 1) * (1 - (1 - x⁻¹) ^ 2 / (x - 1)) =
      (1 - (x ^ 2)⁻¹)⁻¹ * (1 - (x ^ 3)⁻¹)⁻¹ * ((1 - (x ^ 6)⁻¹)⁻¹)⁻¹ := by
  have e2 : 1 - (x ^ 2)⁻¹ = (x ^ 2 - 1) / x ^ 2 := by field_simp
  have e3 : 1 - (x ^ 3)⁻¹ = (x ^ 3 - 1) / x ^ 3 := by field_simp
  have e6 : 1 - (x ^ 6)⁻¹ = (x ^ 6 - 1) / x ^ 6 := by field_simp
  rw [e2, e3, e6, inv_inv]
  field_simp
  ring

/-- The local identity at a prime dividing `h` (`k = 2`, `s = 1`), with `x = q`. -/
lemma ident_dvd (x : ℂ) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (h2 : x ^ 2 - 1 ≠ 0) (h3 : x ^ 3 - 1 ≠ 0)
    (h6 : x ^ 6 - 1 ≠ 0) (h4 : x ^ 2 - x + 1 ≠ 0) :
    x / (x - 1) * (1 - x⁻¹) ^ 2 =
      (1 - (x ^ 2)⁻¹)⁻¹ * (1 - (x ^ 3)⁻¹)⁻¹ * ((1 - (x ^ 6)⁻¹)⁻¹)⁻¹ *
        ((x - 1) ^ 2 / (x ^ 2 - x + 1)) := by
  have e2 : 1 - (x ^ 2)⁻¹ = (x ^ 2 - 1) / x ^ 2 := by field_simp
  have e3 : 1 - (x ^ 3)⁻¹ = (x ^ 3 - 1) / x ^ 3 := by field_simp
  have e6 : 1 - (x ^ 6)⁻¹ = (x ^ 6 - 1) / x ^ 6 := by field_simp
  rw [e2, e3, e6, inv_inv, mul_div_assoc', eq_div_iff h4]
  field_simp
  ring

/-- The generic Euler factor `(1 − q^{−2})^{−1} (1 − q^{−3})^{−1} ((1 − q^{−6})^{−1})^{−1}`. -/
noncomputable def eul (q : ℕ) : ℂ :=
  (1 - (q : ℂ) ^ (-(2 : ℂ)))⁻¹ * (1 - (q : ℂ) ^ (-(3 : ℂ)))⁻¹ * ((1 - (q : ℂ) ^ (-(6 : ℂ)))⁻¹)⁻¹

/-- The correction at a prime dividing `h`, and `1` elsewhere. -/
noncomputable def corr (h : ℤ) (n : ℕ) : ℂ :=
  if (n : ℤ) ∣ h then ((n : ℂ) - 1) ^ 2 / ((n : ℂ) ^ 2 - (n : ℂ) + 1) else 1

lemma locFactor_two_one (h : ℤ) (q : ℕ) (hq : q.Prime) :
    locFactor 2 h q 1 = eul q * corr h q := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hx0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hx1 : (q : ℂ) - 1 ≠ 0 :=
    ne_zero_of_eq_ofReal ((q : ℝ) - 1) (by push_cast; ring) (by linarith)
  have h2 : (q : ℂ) ^ 2 - 1 ≠ 0 :=
    ne_zero_of_eq_ofReal ((q : ℝ) ^ 2 - 1) (by push_cast; ring) (by nlinarith)
  have h3 : (q : ℂ) ^ 3 - 1 ≠ 0 := by
    have hq3 : (8 : ℝ) ≤ (q : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq2 3
      norm_num at this; linarith
    exact ne_zero_of_eq_ofReal ((q : ℝ) ^ 3 - 1) (by push_cast; ring) (by linarith)
  have h6 : (q : ℂ) ^ 6 - 1 ≠ 0 := by
    have hq6 : (64 : ℝ) ≤ (q : ℝ) ^ 6 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq2 6
      norm_num at this; linarith
    exact ne_zero_of_eq_ofReal ((q : ℝ) ^ 6 - 1) (by push_cast; ring) (by linarith)
  have h4 : (q : ℂ) ^ 2 - (q : ℂ) + 1 ≠ 0 :=
    ne_zero_of_eq_ofReal ((q : ℝ) ^ 2 - (q : ℝ) + 1) (by push_cast; ring) (by nlinarith)
  unfold locFactor eul corr
  rw [Complex.cpow_neg_one]
  rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_ofNat, Complex.cpow_ofNat,
    Complex.cpow_ofNat]
  split_ifs with hd
  · exact ident_dvd (q : ℂ) hx0 hx1 h2 h3 h6 h4
  · rw [mul_one]; exact ident_ndvd (q : ℂ) hx0 hx1 h2 h3 h6

lemma hasProd_eul :
    HasProd (fun p : Nat.Primes => eul (p : ℕ)) (riemannZeta 2 * riemannZeta 3 / riemannZeta 6) := by
  have h2 := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have h3 := riemannZeta_eulerProduct_hasProd (s := 3) (by norm_num)
  have h6 := riemannZeta_eulerProduct_hasProd (s := 6) (by norm_num)
  have h6' := h6.inv₀ (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have H := (h2.mul h3).mul h6'
  rw [div_eq_mul_inv]
  exact H

lemma hasProd_corr (h : ℤ) (hh : h ≠ 0) :
    HasProd (fun p : Nat.Primes => corr h (p : ℕ))
      (∏ q ∈ h.natAbs.primeFactors, (((q : ℂ) - 1) ^ 2 / ((q : ℂ) ^ 2 - (q : ℂ) + 1))) := by
  have hS : ∀ p ∉ h.natAbs.primeFactors.subtype Nat.Prime, corr h (p : ℕ) = 1 := by
    intro p hp
    rw [Finset.mem_subtype, Nat.mem_primeFactors] at hp
    have hnd : ¬ ((p : ℕ) : ℤ) ∣ h := fun hd =>
      hp ⟨p.prop, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hh⟩
    simp only [corr, hnd, ite_false]
  have H : HasProd (fun p : Nat.Primes => corr h (p : ℕ))
      (∏ p ∈ h.natAbs.primeFactors.subtype Nat.Prime, corr h (p : ℕ)) :=
    hasProd_prod_of_ne_finset_one hS
  convert H using 1
  rw [Finset.prod_subtype_eq_prod_filter (f := corr h),
    Finset.filter_true_of_mem (fun x hx => (Nat.mem_primeFactors.mp hx).1)]
  refine Finset.prod_congr rfl (fun q hq => ?_)
  have hd : (q : ℤ) ∣ h := Int.natCast_dvd.mpr (Nat.mem_primeFactors.mp hq).2.1
  simp only [corr, hd, ite_true]

theorem titchConst : Titch.TitchConst := by
  intro h hh
  have H := hasProd_eul.mul (hasProd_corr h hh)
  unfold A
  exact (tprod_congr (fun p : Nat.Primes => locFactor_two_one h p p.prop)).trans H.tprod_eq

end FableTitchPins
