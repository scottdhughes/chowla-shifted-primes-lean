import Moduli2Plan

/-!
# Proof of `Moduli2Plan.TupleSum` (intermediate (ii), step (5) of the route), for the Lean gate (node n22)

Fresh module and namespace `TupleSumGate1526`. It imports only the frozen `Moduli2Plan` (frozen closure:
`Moduli2Defs`, `ModuliPlan`, `ModuliDefs`, `FundLemmaDefs`). No pack file is used.

* `mass_sum_swap` : for every `x`, the sum over the primes `h ≤ ⌊2x⌋ + 2` of `lwMass` is the sum over the tuples of
 `modelSum` (a finite interchange of the two sums in `Moduli.Sh` at a real `G`).
* `recip_sum_eq_prod` : the sum over the tuples of `1 / tupleProd a` is the product over the `N + 1` bands of
 `Moduli.Vsum 2 (w N κ x i)` (every `N`, `κ`, `x`; empty bands allowed).
* `half_le_Vsum` : from the data of `Moduli.BandEst`, `1/2 ≤ Vsum 2 v` once `v ≥ max 1 (C / (log 2 - 1/2))`.
* `tupleSum` : `Moduli2Plan.TupleSum`, with `m = m1 (1/2)^(N+1)` and `x2 = max x1 (max x3 1)`, where `m1, x1` come from
 `OneTupleBody` at `(κ, B, N)` and `x3` makes `(log x)^(k κ) ≥ max 1 (C / (log 2 - 1/2))`.
-/

namespace TupleSumGate1526

open Finset Filter Moduli2Plan ModuliPlan

/-- The sum over the primes `h ≤ ⌊2x⌋ + 2` of the model mass is the sum over the tuples of the model sum. -/
theorem mass_sum_swap (N : ℕ) (B κ x : ℝ) :
    ∑ h ∈ (Icc 1 (⌊2 * x⌋₊ + 2)).filter Nat.Prime, lwMass N B κ x h =
      ∑ a : Tuples N κ x, modelSum B x (tupleProd a) := by
  classical
  unfold lwMass modelSum Moduli.Sh hPrimes
  simp only [Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hcond : (x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - 2 : ℤ) : ℝ) ∧
      (((((∏ i, (a i).1) * h : ℕ) : ℤ) - 2 : ℤ) : ℝ) ≤ 2 * x) ↔
      (x < ((shift (tupleProd a) h : ℤ) : ℝ) ∧ ((shift (tupleProd a) h : ℤ) : ℝ) ≤ 2 * x) := Iff.rfl
  by_cases hp : h.Prime
  · by_cases hc : x < ((shift (tupleProd a) h : ℤ) : ℝ) ∧ ((shift (tupleProd a) h : ℤ) : ℝ) ≤ 2 * x
    · rw [ite_eq_left hp, ite_eq_left (hcond.mpr hc), ite_eq_left ⟨hp, hc⟩]
      rfl
    · rw [ite_eq_left hp, ite_eq_right (fun h' => hc (hcond.mp h')), ite_eq_right (fun h' => hc h'.2)]
      simp
  · rw [ite_eq_right hp, ite_eq_right (fun h' => hp h'.1)]

/-- The sum over the tuples of `1 / a` is the product of the `N + 1` band sums. -/
theorem recip_sum_eq_prod (N : ℕ) (κ x : ℝ) :
    ∑ a : Tuples N κ x, (1 : ℝ) / (tupleProd a : ℝ) = ∏ i : Fin (N + 1), Moduli.Vsum 2 (w N κ x i) := by
  classical
  have hps := Fintype.prod_sum (fun (i : Fin (N + 1)) (p : {p : ℕ // p ∈ Moduli.band 2 (w N κ x i)}) =>
    (1 : ℝ) / (p.val : ℝ))
  have hterm : ∀ a : Tuples N κ x, (1 : ℝ) / (tupleProd a : ℝ) = ∏ i, (1 : ℝ) / ((a i).val : ℝ) := by
    intro a
    simp only [tupleProd, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← hps]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Moduli.Vsum
  exact (Finset.sum_subtype (Moduli.band 2 (w N κ x i)) (fun _ => Iff.rfl) (fun p : ℕ => (1 : ℝ) / p)).symm

/-- From the data of `BandEst`: the band sum at `c = 2` is at least `1/2` once `v ≥ max 1 (C / (log 2 - 1/2))`. -/
theorem half_le_Vsum {C : ℝ}
    (hC : ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w → |Moduli.Vsum c w - Real.log c| ≤ C / w)
    {v : ℝ} (hv : max 1 (C / (Real.log 2 - 1 / 2)) ≤ v) : (1 / 2 : ℝ) ≤ Moduli.Vsum 2 v := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hδ : 0 < Real.log 2 - 1 / 2 := by norm_num at hl2 ⊢; linarith
  have hv1 : 1 ≤ v := le_trans (le_max_left _ _) hv
  have hvpos : 0 < v := by linarith
  have hvC : C / (Real.log 2 - 1 / 2) ≤ v := le_trans (le_max_right _ _) hv
  have hlog : Real.log 2 ≤ v := by norm_num at hl2'; linarith
  have habs := hC 2 (by norm_num) v hlog
  have hCv : C / v ≤ Real.log 2 - 1 / 2 := by
    rw [div_le_iff₀ hvpos]
    rw [div_le_iff₀ hδ] at hvC
    linarith
  have hlow := (abs_le.mp habs).1
  linarith

/-- Intermediate (ii): `OneTupleBody → BandEst → TupleSumBody`. -/
theorem tupleSum : Moduli2Plan.TupleSum := by
  intro hOne hBand κ hκ B N
  obtain ⟨m1, x1, hm1, h1⟩ := hOne κ hκ B N
  obtain ⟨C, _hC0, hC⟩ := hBand
  have hk : 0 < k κ := lt_min (by linarith) (by norm_num)
  obtain ⟨x3, hx3⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hk).comp Real.tendsto_log_atTop).eventually_ge_atTop
      (max 1 (C / (Real.log 2 - 1 / 2))))
  refine ⟨m1 * (1 / 2) ^ (N + 1), max x1 (max x3 1), mul_pos hm1 (by positivity), fun x hx => ?_⟩
  have hx1 : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxge1 : 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hL : 0 ≤ Real.log x := Real.log_nonneg hxge1
  have hT : max 1 (C / (Real.log 2 - 1 / 2)) ≤ Real.log x ^ k κ := hx3 x hx3'
  have hband : ∀ i : Fin (N + 1), (1 / 2 : ℝ) ≤ Moduli.Vsum 2 (w N κ x i) := by
    intro i
    apply half_le_Vsum hC
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ i.val := one_le_pow₀ (by norm_num)
    calc max 1 (C / (Real.log 2 - 1 / 2)) ≤ Real.log x ^ k κ := hT
      _ = Real.log x ^ k κ * 1 := (mul_one _).symm
      _ ≤ Real.log x ^ k κ * (16 : ℝ) ^ i.val :=
          mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg hL _)
      _ = w N κ x i := rfl
  have hprod : (1 / 2 : ℝ) ^ (N + 1) ≤ ∏ i : Fin (N + 1), Moduli.Vsum 2 (w N κ x i) := by
    calc (1 / 2 : ℝ) ^ (N + 1) = ∏ _i : Fin (N + 1), (1 / 2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin (N + 1), Moduli.Vsum 2 (w N κ x i) :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hband i)
  have hcoef : 0 ≤ m1 * x / Real.log x :=
    div_nonneg (mul_nonneg hm1.le (by linarith)) hL
  rw [mass_sum_swap]
  calc m1 * (1 / 2) ^ (N + 1) * x / Real.log x
        = m1 * x / Real.log x * (1 / 2) ^ (N + 1) := by ring
    _ ≤ m1 * x / Real.log x * ∏ i : Fin (N + 1), Moduli.Vsum 2 (w N κ x i) :=
        mul_le_mul_of_nonneg_left hprod hcoef
    _ = m1 * x / Real.log x * ∑ a : Tuples N κ x, (1 : ℝ) / (tupleProd a : ℝ) := by
        rw [recip_sum_eq_prod]
    _ = ∑ a : Tuples N κ x, m1 * x / ((tupleProd a : ℝ) * Real.log x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ ∑ a : Tuples N κ x, modelSum B x (tupleProd a) :=
        Finset.sum_le_sum fun a _ => h1 x hx1 a

end TupleSumGate1526
