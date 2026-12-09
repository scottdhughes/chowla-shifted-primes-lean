import Par2Defs
import ModuliAuxDimension

/-!
# Parity2, intermediate (ii), step (4): `c / log Z ≤ V ≤ C / log Z` from `Moduli.BandEst`

Fresh module and namespace `VBounds1567`. Imports `Par2Defs` (with it `ModuliDefs`, `FundLemmaDefs`, `BVDefs`, all in
the module's frozen closure) and ONE unchanged pack file, `ModuliAuxDimension` (moduli_pack; it imports Mathlib and
`ModuliDefs` only). No other pack file.

The objects are the same text as in the plan draft `Par2Plan.lean` (n14) and in intermediate (i) (n11, n16):
* `zc Z = ⌊Z⌋₊ + 1` (a natural number, as a real): the primes `< zc Z` are the primes `≤ Z`;
* `dens ν q = 0` if `(q : ℤ) ∣ ν`, `1/(q - 1)` otherwise;
* `V ν Z = FundLemma.V (dens ν) (zc Z) = ∏_{q ≤ Z prime} (1 - dens ν q)`.

Lower bound. `ModuliAux.bandEst_implies_dim` gives one `K ≥ 1` with `FundLemma.Dim g 1 K z` for every `g` with
`g 2 = 0`, `g q ≤ 1/(q-1)` (primes `q ≥ 3`) and every `z ≥ 2`. At `w = 2 < z = zc Z` (`zc Z ≥ 3`): `V g 2 = 1` (the
empty product), so `1 ≤ K (log z / log 2) V`; and `log z ≤ log (Z + 1) ≤ log (Z ^ 2) = 2 log Z`.
So `V ≥ (log 2 / (2 K)) / log Z`.

Upper bound, way (a) of the goal. For every prime `q`: `1 - dens ν q ≤ exp (-(1/q) + [q ∣ ν] (1/q))`
(`q ∣ ν`: both sides are `1`; otherwise `q ≥ 3` and `1 - 1/(q-1) ≤ 1 - 1/q ≤ exp (-1/q)`). Hence
`V ≤ exp (-∑_{q ≤ Z} 1/q + A ν)` with `A ν = ∑_{q ∈ primeFactors |ν|} 1/q`. The band
`Moduli.band (log Z / log 2) (log 2)` is the set of primes of `(2, Z]` (`ModuliAux.mem_band_iff`), contained in the
primes `≤ Z`, and the band estimate at `c = log Z / log 2 ≥ 1`, `w = log 2` gives
`∑_{2 < q ≤ Z} 1/q ≥ log (log Z / log 2) - C / log 2`. So `V ≤ exp (C / log 2 + A ν) log 2 / log Z`.
For `2 ≤ Z < 3` the band is empty; the argument needs no case split (the band estimate itself then says
`log (log Z / log 2) ≤ C / log 2`).
-/

namespace VBounds1567

open Finset

/-- The integer `z = ⌊Z⌋₊ + 1` of the sieve (the text of `ModuliAux.cutoff` and of `Par2Plan.zc`). -/
noncomputable def zc (Z : ℝ) : ℝ := ((⌊Z⌋₊ + 1 : ℕ) : ℝ)

/-- The density: `0` at the `q ∣ ν`, `1/(q - 1)` elsewhere (the text of `Par2Plan.dens`). -/
noncomputable def dens (ν : ℤ) (q : ℕ) : ℝ :=
  if (q : ℤ) ∣ ν then 0 else 1 / ((q : ℝ) - 1)

/-- `V = FundLemma.V g z` with `g = dens ν`, `z = zc Z` (the text of `Par2Plan.V`). -/
noncomputable def V (ν : ℤ) (Z : ℝ) : ℝ := FundLemma.V (dens ν) (zc Z)

/-- For every even `ν ≠ 0` there are `c > 0` and `C` with `c / log Z ≤ V ≤ C / log Z` for every real `Z ≥ 2`
(the text of `Par2Plan.VBoundsBody`). -/
def VBoundsBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ c C : ℝ, 0 < c ∧ ∀ Z : ℝ, 2 ≤ Z →
    c / Real.log Z ≤ V ν Z ∧ V ν Z ≤ C / Real.log Z

/-- Intermediate (ii): from the band estimate (the text of `Par2Plan.VBounds`). -/
def VBounds : Prop := Moduli.BandEst → VBoundsBody

/-- The constant of the upper bound coming from the primes dividing `ν`: `∑_{q ∣ ν prime} 1/q`. -/
noncomputable def A (ν : ℤ) : ℝ := ∑ q ∈ ν.natAbs.primeFactors, (1 : ℝ) / q

/-! ## The density -/

lemma dens_two {ν : ℤ} (hν : Even ν) : dens ν 2 = 0 := by
  have h2 : ((2 : ℕ) : ℤ) ∣ ν := by exact_mod_cast even_iff_two_dvd.mp hν
  simp only [dens, h2, ite_true]

lemma dens_le (ν : ℤ) {q : ℕ} (hq : 2 ≤ q) : dens ν q ≤ 1 / ((q : ℝ) - 1) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold dens
  split_ifs
  · exact div_nonneg zero_le_one (by linarith)
  · exact le_refl _

lemma dens_le_one (ν : ℤ) {q : ℕ} (hq : 2 ≤ q) : dens ν q ≤ 1 := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine (dens_le ν hq).trans ?_
  rw [div_le_one (by linarith)]
  linarith

/-! ## The cutoff -/

lemma floor_ge_two {Z : ℝ} (hZ : 2 ≤ Z) : 2 ≤ ⌊Z⌋₊ := Nat.le_floor (by exact_mod_cast hZ)

lemma three_le_zc {Z : ℝ} (hZ : 2 ≤ Z) : (3 : ℝ) ≤ zc Z := by
  have h := floor_ge_two hZ
  have h' : (3 : ℝ) ≤ ((⌊Z⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ ⌊Z⌋₊ + 1 by omega)
  exact h'

lemma lt_zc (Z : ℝ) : Z < zc Z := by
  unfold zc
  push_cast
  exact Nat.lt_floor_add_one Z

lemma zc_le {Z : ℝ} (hZ : 0 ≤ Z) : zc Z ≤ Z + 1 := by
  unfold zc
  push_cast
  linarith [Nat.floor_le hZ]

lemma log_zc_le {Z : ℝ} (hZ : 2 ≤ Z) : Real.log (zc Z) ≤ 2 * Real.log Z := by
  have h3 := three_le_zc hZ
  have hsq : zc Z ≤ Z ^ 2 := by
    have := zc_le (show (0 : ℝ) ≤ Z by linarith)
    nlinarith
  have hl := Real.log_le_log (by linarith) hsq
  rw [Real.log_pow] at hl
  simpa using hl

/-- The primes `< 2`: none. -/
lemma primesLT_two : FundLemma.primesLT 2 = ∅ := by
  ext q
  simp only [ModuliAux.mem_primesLT_iff, Finset.notMem_empty, iff_false, not_and, not_lt]
  intro hp
  exact_mod_cast hp.two_le

lemma V_two (g : ℕ → ℝ) : FundLemma.V g 2 = 1 := by
  simp only [FundLemma.V, primesLT_two, Finset.prod_empty]

/-! ## Lower bound, from the dimension condition at `w = 2` -/

theorem lower (K : ℝ) (hK : 1 ≤ K)
    (hdim : ∀ g : ℕ → ℝ, g 2 = 0 → (∀ q, q.Prime → 3 ≤ q → g q ≤ 1 / ((q : ℝ) - 1)) →
      ∀ z : ℝ, 2 ≤ z → FundLemma.Dim g 1 K z)
    (ν : ℤ) (hν : Even ν) (Z : ℝ) (hZ : 2 ≤ Z) :
    Real.log 2 / (2 * K) / Real.log Z ≤ V ν Z := by
  have hz3 := three_le_zc hZ
  have hD := hdim (dens ν) (dens_two hν) (fun q _ hq => dens_le ν (by omega)) (zc Z) (by linarith)
    2 le_rfl (by linarith)
  rw [V_two, Real.rpow_one] at hD
  change 1 ≤ K * (Real.log (zc Z) / Real.log 2) * V ν Z at hD
  have hl2 : 0 < Real.log 2 := ModuliAux.log_two_pos
  have hlz : 0 < Real.log (zc Z) := Real.log_pos (by linarith)
  have hlZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hlzZ := log_zc_le hZ
  have hVpos : 0 < V ν Z := by
    by_contra h
    replace h := le_of_not_gt h
    have : K * (Real.log (zc Z) / Real.log 2) * V ν Z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have h1 : Real.log 2 ≤ K * Real.log (zc Z) * V ν Z := by
    have e : K * (Real.log (zc Z) / Real.log 2) * V ν Z = (K * Real.log (zc Z) * V ν Z) / Real.log 2 := by
      ring
    rw [e, le_div_iff₀ hl2, one_mul] at hD
    exact hD
  have h2 : K * Real.log (zc Z) * V ν Z ≤ K * (2 * Real.log Z) * V ν Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlzZ (by linarith)) hVpos.le
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith

/-! ## Upper bound, way (a): `1 - t ≤ exp (-t)` and the band `(2, Z]` -/

lemma factor_le {ν : ℤ} (hν0 : ν ≠ 0) (hν : Even ν) {q : ℕ} (hq : q.Prime) :
    1 - dens ν q ≤
      Real.exp (-(1 / (q : ℝ)) + (if q ∈ ν.natAbs.primeFactors then 1 / (q : ℝ) else 0)) := by
  by_cases hd : (q : ℤ) ∣ ν
  · have hmem : q ∈ ν.natAbs.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hq, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hν0⟩
    simp only [dens, hd, ite_true, hmem, sub_zero, neg_add_cancel, Real.exp_zero, le_refl]
  · have hmem : q ∉ ν.natAbs.primeFactors := by
      intro h
      exact hd (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hd (by exact_mod_cast even_iff_two_dvd.mp hν)
    have hq3 : (3 : ℝ) ≤ q := by
      have := hq.two_le
      exact_mod_cast (show 3 ≤ q by omega)
    simp only [dens, hd, ite_false, hmem, add_zero]
    have h1 : 1 / (q : ℝ) ≤ 1 / ((q : ℝ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 := Real.add_one_le_exp (-(1 / (q : ℝ)))
    linarith

theorem upper (C : ℝ)
    (hb : ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w → |Moduli.Vsum c w - Real.log c| ≤ C / w)
    {ν : ℤ} (hν0 : ν ≠ 0) (hν : Even ν) (Z : ℝ) (hZ : 2 ≤ Z) :
    V ν Z ≤ Real.exp (C / Real.log 2 + A ν) * Real.log 2 / Real.log Z := by
  classical
  set P := FundLemma.primesLT (zc Z) with hP
  set F := ν.natAbs.primeFactors with hF
  set c := Real.log Z / Real.log 2 with hc_def
  have hl2 : 0 < Real.log 2 := ModuliAux.log_two_pos
  have hlZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hlZ2 : Real.log 2 ≤ Real.log Z := Real.log_le_log (by norm_num) hZ
  have hc : 1 ≤ c := (one_le_div hl2).mpr hlZ2
  have hcpos : 0 < c := by linarith
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hexpZ : Real.exp (c * Real.log 2) = Z := by
    rw [hc_def, div_mul_cancel₀ _ hl2.ne', Real.exp_log (by linarith)]
  -- the band `(2, Z]` lies inside the primes `≤ Z`
  have hBP : Moduli.band c (Real.log 2) ⊆ P := by
    intro q hq
    rw [ModuliAux.mem_band_iff, hexp2, hexpZ] at hq
    rw [hP, ModuliAux.mem_primesLT_iff]
    exact ⟨hq.1, lt_of_le_of_lt hq.2.2 (lt_zc Z)⟩
  have hband : Real.log c - C / Real.log 2 ≤ Moduli.Vsum c (Real.log 2) := by
    have h := (abs_le.mp (hb c hc (Real.log 2) le_rfl)).1
    linarith
  have hsumP : Moduli.Vsum c (Real.log 2) ≤ ∑ q ∈ P, (1 : ℝ) / q := by
    unfold Moduli.Vsum
    exact Finset.sum_le_sum_of_subset_of_nonneg hBP (fun q _ _ => by positivity)
  have hsumF : (∑ q ∈ P, (if q ∈ F then (1 : ℝ) / q else 0)) ≤ A ν := by
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun q _ _ => by positivity)
  -- the product, factor by factor
  have hprod : V ν Z ≤ ∏ q ∈ P, Real.exp (-(1 / (q : ℝ)) + (if q ∈ F then 1 / (q : ℝ) else 0)) := by
    unfold V FundLemma.V
    apply Finset.prod_le_prod₀
    · intro q hq
      have hqp := ((ModuliAux.mem_primesLT_iff _ q).mp hq).1
      linarith [dens_le_one ν hqp.two_le]
    · intro q hq
      exact factor_le hν0 hν ((ModuliAux.mem_primesLT_iff _ q).mp hq).1
  rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hprod
  have hexp_le : Real.exp (-(∑ q ∈ P, (1 : ℝ) / q) + ∑ q ∈ P, (if q ∈ F then (1 : ℝ) / q else 0)) ≤
      Real.exp (-Real.log c + (C / Real.log 2 + A ν)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hfinal : Real.exp (-Real.log c + (C / Real.log 2 + A ν)) =
      Real.exp (C / Real.log 2 + A ν) * Real.log 2 / Real.log Z := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log hcpos, hc_def, inv_div]
    ring
  exact hprod.trans (hexp_le.trans hfinal.le)

/-! ## Intermediate (ii) -/

/-- The bounds with explicit constants: `C ≥ 0` is the constant of the band estimate, `K = ModuliAux.dimensionK C`. -/
theorem vBounds_const (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w → |Moduli.Vsum c w - Real.log c| ≤ C / w)
    {ν : ℤ} (hν0 : ν ≠ 0) (hν : Even ν) (Z : ℝ) (hZ : 2 ≤ Z) :
    Real.log 2 / (2 * ModuliAux.dimensionK C) / Real.log Z ≤ V ν Z ∧
      V ν Z ≤ Real.exp (C / Real.log 2 + A ν) * Real.log 2 / Real.log Z := by
  obtain ⟨hK, hdim⟩ := ModuliAux.dimension_with_constant C hC hb
  exact ⟨lower _ hK hdim ν hν Z hZ, upper C hb hν0 hν Z hZ⟩

/-- Intermediate (ii) of the plan, step (4) of the route. -/
theorem vBounds : VBounds := by
  rintro ⟨C, hC, hb⟩ ν hν0 hν
  have hK := ModuliAux.dimensionK_ge_one hC
  refine ⟨Real.log 2 / (2 * ModuliAux.dimensionK C), Real.exp (C / Real.log 2 + A ν) * Real.log 2,
    div_pos ModuliAux.log_two_pos (by linarith), ?_⟩
  intro Z hZ
  exact vBounds_const C hC hb hν0 hν Z hZ

/-- The same statement with every definition of this file written out (the statement of the issue). -/
theorem vBounds_explicit : Moduli.BandEst →
    ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ c C : ℝ, 0 < c ∧ ∀ Z : ℝ, 2 ≤ Z →
      c / Real.log Z ≤
          FundLemma.V (fun q : ℕ => if (q : ℤ) ∣ ν then 0 else 1 / ((q : ℝ) - 1)) ((⌊Z⌋₊ + 1 : ℕ) : ℝ) ∧
        FundLemma.V (fun q : ℕ => if (q : ℤ) ∣ ν then 0 else 1 / ((q : ℝ) - 1)) ((⌊Z⌋₊ + 1 : ℕ) : ℝ) ≤
          C / Real.log Z :=
  vBounds

/-! ## Controls: each hypothesis on `ν` is needed -/

/-- Odd `ν`: `dens ν 2 = 1`, so `V = 0` for `Z ≥ 2`, and no `c > 0` gives the lower bound. -/
theorem V_odd {ν : ℤ} (hν : ¬ Even ν) {Z : ℝ} (hZ : 2 ≤ Z) : V ν Z = 0 := by
  have h2 : ¬ ((2 : ℕ) : ℤ) ∣ ν := by
    intro h
    exact hν (even_iff_two_dvd.mpr (by exact_mod_cast h))
  have hmem : 2 ∈ FundLemma.primesLT (zc Z) := by
    rw [ModuliAux.mem_primesLT_iff]
    exact ⟨Nat.prime_two, by have := lt_zc Z; push_cast; linarith⟩
  unfold V FundLemma.V
  apply Finset.prod_eq_zero hmem
  simp only [dens, h2, ite_false]
  norm_num

theorem control_odd : ¬ ∃ c : ℝ, 0 < c ∧ ∀ Z : ℝ, 2 ≤ Z → c / Real.log Z ≤ V 1 Z := by
  rintro ⟨c, hc, h⟩
  have h2 := h 2 le_rfl
  rw [V_odd (by decide) le_rfl] at h2
  have : 0 < c / Real.log 2 := div_pos hc ModuliAux.log_two_pos
  linarith

/-- `ν = 0`: every `q` divides `0`, so `V = 1`, and no `C` gives the upper bound. -/
theorem V_zero (Z : ℝ) : V 0 Z = 1 := by
  unfold V FundLemma.V
  apply Finset.prod_eq_one
  intro q _
  simp only [dens, dvd_zero, ite_true, sub_zero]

theorem control_zero : ¬ ∃ C : ℝ, ∀ Z : ℝ, 2 ≤ Z → V 0 Z ≤ C / Real.log Z := by
  rintro ⟨C, h⟩
  have hZ : (2 : ℝ) ≤ Real.exp (|C| + 1) := by
    have h1 := Real.add_one_le_exp (|C| + 1)
    linarith [abs_nonneg C]
  have h' := h _ hZ
  rw [V_zero, Real.log_exp, le_div_iff₀ (by positivity), one_mul] at h'
  linarith [le_abs_self C]

/-! ## Pins of the definitions (values at small arguments) -/

lemma primesLT_zc_nat (n : ℕ) : FundLemma.primesLT (zc n) = (Finset.range (n + 1)).filter Nat.Prime := by
  simp only [FundLemma.primesLT, zc, Nat.floor_natCast, Nat.ceil_natCast]

/-- `V 2 2 = 1`, `V 2 3 = 1/2`, `V 2 5 = 3/8`, `V 6 5 = 3/4`, `V (-6) 3 = 1`, `V 2 (5/2) = 1`; `zc (5/2) = 3`. -/
theorem pin :
    zc (5 / 2) = 3 ∧ V 2 2 = 1 ∧ V 2 3 = 1 / 2 ∧ V 2 5 = 3 / 8 ∧ V 6 5 = 3 / 4 ∧ V (-6) 3 = 1 ∧
      V 2 (5 / 2) = 1 := by
  have hz : zc (5 / 2) = 3 := by
    have hf : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    simp only [zc, hf]
    norm_num
  have h2 : FundLemma.primesLT (zc 2) = {2} := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, primesLT_zc_nat]; decide
  have h3 : FundLemma.primesLT (zc 3) = {2, 3} := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, primesLT_zc_nat]; decide
  have h5 : FundLemma.primesLT (zc 5) = {2, 3, 5} := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, primesLT_zc_nat]; decide
  have h52 : FundLemma.primesLT (zc (5 / 2)) = {2} := by
    rw [hz, show (3 : ℝ) = ((2 + 1 : ℕ) : ℝ) by norm_num]
    simp only [FundLemma.primesLT, Nat.ceil_natCast]
    decide
  refine ⟨hz, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [V, FundLemma.V, h2, h3, h5, h52, dens] <;> norm_num

end VBounds1567
