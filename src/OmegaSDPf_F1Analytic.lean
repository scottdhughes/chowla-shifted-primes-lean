import OmegaSDPlan

/-!
# `OmegaSDPlan.F1Analytic` from `OmegaSDPlan.ArithMaj`

Given `R1 ∈ (0, 3)`, `ArithMaj` at `R1` gives `σ0 < 1`, `M` and `B : ℕ → ℝ` with
`∑_{1 ≤ m ≤ n} B(m) m^{-σ0} ≤ M` for all `n` and `‖b_{w,z}(m)‖ ≤ B(m)` for all `w ≥ 3`, `‖z‖ ≤ R1`, `m`.
* `B ≥ 0` is FORCED by the statement: `B(m) ≥ ‖b_{3,0}(m)‖ ≥ 0` (`w = 3`, `z = 0` are admissible).
* `M ≥ 0`: the partial sum at `n = 0` is empty.
* For `m ≥ 1`, `m^{-1} ≤ m^{-σ0}` since `σ0 ≤ 1`; at `m = 0`, `B 0 / 0 = 0` in Lean. Hence the partial
 sums of `u(m) := B(m)/m` are at most `M`, so `u` is summable with `∑' u ≤ M`
 (`summable_of_sum_range_le`, `Real.tsum_le_of_sum_range_le`).
* Each `z ↦ b_{w,z}(m)/m` is entire: a finite sum over `m.divisorsAntidiagonal` of
 `a_w(d) z^{Ω d} d_{-z}(e)`, and `d_{-z}(e)` is a finite product of `eval (-z) (ascPochhammer ℂ j) / j!`.
* Domination `‖b_{w,z}(m)/m‖ ≤ u(m)` on `‖z‖ ≤ R1`, uniformly in `w ≥ 3`:
 `Complex.differentiableOn_tsum_of_summable_norm` gives differentiability on `ball 0 R1`, and
 `tsum_of_norm_bounded` gives `‖F1(b_{w,z})‖ ≤ ∑' u ≤ M` on `‖z‖ ≤ R1`.
The constant of `F1Analytic` is the `M` of `ArithMaj` at the same `R1` (independent of `w`, `z`).
Gate: `pg lean <F1Analytic node> --uses <ArithMaj node> --file OmegaSDPf_F1Analytic.lean
--module OmegaSDPf_F1Analytic --decl OmegaSDPf_F1Analytic.main`.
-/

namespace OmegaSDPf_F1Analytic

open Finset OmegaSD OmegaSDPlan

/-- `z ↦ d_{-z}(p^j) = eval (-z) (ascPochhammer ℂ j) / j!` is entire. -/
theorem differentiable_dzPP_neg (j : ℕ) : Differentiable ℂ (fun z : ℂ => dzPP (-z) j) := by
  have hp : Differentiable ℂ (fun z : ℂ => (ascPochhammer ℂ j).eval (-z)) :=
    (Polynomial.differentiable (ascPochhammer ℂ j)).comp differentiable_neg
  show Differentiable ℂ (fun z : ℂ => (ascPochhammer ℂ j).eval (-z) / (j.factorial : ℂ))
  exact hp.div_const _

/-- `z ↦ d_{-z}(n)` is entire (a finite product of entire functions; `0` at `n = 0`). -/
theorem differentiable_dz_neg (n : ℕ) : Differentiable ℂ (fun z : ℂ => dz (-z) n) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : (fun z : ℂ => dz (-z) 0) = fun _ => (0 : ℂ) := by
      funext z
      simp [dz]
    rw [h0]
    exact differentiable_const _
  · have h1 : (fun z : ℂ => dz (-z) n) =
        fun z => ∏ p ∈ n.primeFactors, dzPP (-z) (n.factorization p) := by
      funext z
      simp [dz, hn]
    rw [h1]
    exact Differentiable.fun_finsetProd (fun p _ => differentiable_dzPP_neg _)

/-- `z ↦ b_{w,z}(m)` is entire: a finite sum over `m.divisorsAntidiagonal`. -/
theorem differentiable_bwz (w : ℝ) (m : ℕ) : Differentiable ℂ (fun z : ℂ => bwz w z m) := by
  have h : (fun z : ℂ => bwz w z m) = fun z => ∑ x ∈ m.divisorsAntidiagonal,
      aw w x.1 * z ^ ArithmeticFunction.cardFactors x.1 * dz (-z) x.2 := rfl
  rw [h]
  apply Differentiable.fun_sum
  intro x _
  exact ((differentiable_const _).mul (differentiable_pow _)).mul (differentiable_dz_neg x.2)

/-- The reduction of the partial sums of `B(m)/m` to those of `ArithMaj`. -/
theorem partial_le {σ0 M : ℝ} {B : ℕ → ℝ} (hσ0 : σ0 < 1) (hB0 : ∀ m, 0 ≤ B m)
    (hBsum : ∀ n : ℕ, ∑ m ∈ Icc 1 n, B m * (m : ℝ) ^ (-σ0) ≤ M) (n : ℕ) :
    ∑ m ∈ range n, B m / (m : ℝ) ≤ M := by
  have hu0 : ∀ m : ℕ, 0 ≤ B m / (m : ℝ) := fun m => div_nonneg (hB0 m) (Nat.cast_nonneg m)
  have h1 : ∑ m ∈ range n, B m / (m : ℝ) ≤ ∑ m ∈ range (n + 1), B m / (m : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.le_succ n))
      (fun i _ _ => hu0 i)
  have hrange : range (n + 1) = insert 0 (Icc 1 n) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Icc 1 n := by simp
  have h2 : ∑ m ∈ range (n + 1), B m / (m : ℝ) = ∑ m ∈ Icc 1 n, B m / (m : ℝ) := by
    rw [hrange, Finset.sum_insert h0]
    simp
  have h3 : ∑ m ∈ Icc 1 n, B m / (m : ℝ) ≤ ∑ m ∈ Icc 1 n, B m * (m : ℝ) ^ (-σ0) := by
    apply Finset.sum_le_sum
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hpow : (m : ℝ) ^ (-1 : ℝ) ≤ (m : ℝ) ^ (-σ0) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    rw [Real.rpow_neg_one] at hpow
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hpow (hB0 m)
  linarith [hBsum n]

theorem main (hM : ArithMaj) : F1Analytic := by
  intro R1 hR1 hR13
  obtain ⟨σ0, M, B, hσ0, hBsum, hB⟩ := hM R1 hR1 hR13
  -- `B ≥ 0` is forced: take `w = 3`, `z = 0`
  have hz0 : ‖(0 : ℂ)‖ ≤ R1 := by simp [hR1.le]
  have hB0 : ∀ m, 0 ≤ B m := fun m => le_trans (norm_nonneg _) (hB 3 le_rfl 0 hz0 m)
  -- the majorant `u m = B m / m`
  have hu0 : ∀ m : ℕ, 0 ≤ B m / (m : ℝ) := fun m => div_nonneg (hB0 m) (Nat.cast_nonneg m)
  have hpartial : ∀ n : ℕ, ∑ m ∈ range n, B m / (m : ℝ) ≤ M := partial_le hσ0 hB0 hBsum
  have hsum : Summable (fun m : ℕ => B m / (m : ℝ)) := summable_of_sum_range_le hu0 hpartial
  have htsum : ∑' m : ℕ, B m / (m : ℝ) ≤ M := Real.tsum_le_of_sum_range_le hu0 hpartial
  -- domination of the terms on `‖z‖ ≤ R1`, uniformly in `w ≥ 3`
  have hdom : ∀ w : ℝ, 3 ≤ w → ∀ z : ℂ, ‖z‖ ≤ R1 → ∀ m : ℕ,
      ‖bwz w z m / (m : ℂ)‖ ≤ B m / (m : ℝ) := by
    intro w hw z hz m
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hB w hw z hz m) (Nat.cast_nonneg m)
  refine ⟨M, fun w hw => ⟨?_, ?_⟩⟩
  · -- differentiability on the open disc
    apply Complex.differentiableOn_tsum_of_summable_norm hsum
    · intro m
      exact ((differentiable_bwz w m).div_const _).differentiableOn
    · exact Metric.isOpen_ball
    · intro m z hz
      exact hdom w hw z (le_of_lt (mem_ball_zero_iff.mp hz)) m
  · -- the bound on the closed disc
    intro z hz
    exact le_trans (tsum_of_norm_bounded hsum.hasSum (hdom w hw z hz)) htsum

end OmegaSDPf_F1Analytic
