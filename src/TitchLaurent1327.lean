import TitchPlan
import OwnerTitch2

/-!
# `TitchPlan.LaurentMatch`

Route (n40, sec. 5-7): `G s = ζ1(s)^k / s` is analytic at `1` (`OwnerTitch.zeta1_analytic`), so its
Taylor polynomial of degree `< k` approximates it to `O(x^k)` on `1 + x`, `x > 0` small
(`AnalyticAt.hasFPowerSeriesAt`, `HasFPowerSeriesAt.isBigO_sub_partialSum_pow`). Multiplying the bounded
expression by `x^(k+1)` gives a polynomial in `x` of degree `≤ k` bounded by `C x^(k+1)` near `0`, and such a
polynomial is zero (`poly_coeffs_zero`). Only the real axis is used.
-/

namespace TitchLaurent1327

open Finset Titch Filter Topology

/-- A polynomial `∑_{i<n} b_i x^i` bounded by `C x^n` on `(0, δ]` has all its coefficients zero. -/
lemma poly_coeffs_zero : ∀ (n : ℕ) (b : ℕ → ℂ) (δ C : ℝ), 0 < δ →
    (∀ x : ℝ, 0 < x → x ≤ δ → ‖∑ i ∈ range n, b i * (x : ℂ) ^ i‖ ≤ C * x ^ n) →
    ∀ i < n, b i = 0 := by
  intro n
  induction n with
  | zero => intro b δ C _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro b δ C hδ hb
    have hb0 : b 0 = 0 := by
      have hcont : Continuous (fun x : ℝ => ∑ i ∈ range (n + 1), b i * (x : ℂ) ^ i) := by
        fun_prop
      have h1 : Tendsto (fun x : ℝ => ∑ i ∈ range (n + 1), b i * (x : ℂ) ^ i) (𝓝[>] 0)
          (𝓝 (b 0)) := by
        have h0 : (∑ i ∈ range (n + 1), b i * ((0 : ℝ) : ℂ) ^ i) = b 0 := by
          rw [Finset.sum_range_succ']
          simp
        have := hcont.tendsto 0
        rw [h0] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun x : ℝ => ∑ i ∈ range (n + 1), b i * (x : ℂ) ^ i) (𝓝[>] 0)
          (𝓝 0) := by
        have hC : Tendsto (fun x : ℝ => C * x ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
          have : Tendsto (fun x : ℝ => C * x ^ (n + 1)) (𝓝 0) (𝓝 (C * 0 ^ (n + 1))) :=
            (continuous_const.mul (continuous_pow (n + 1))).tendsto 0
          rw [zero_pow (Nat.succ_ne_zero n), mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hC
        filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
        exact hb x hx.1 hx.2.le
      exact tendsto_nhds_unique h1 h2
    have hrest : ∀ i < n, b (i + 1) = 0 := by
      apply ih (fun i => b (i + 1)) δ C hδ
      intro x hx hxδ
      have h := hb x hx hxδ
      rw [Finset.sum_range_succ', hb0, zero_mul, add_zero] at h
      have heq : ∑ i ∈ range n, b (i + 1) * (x : ℂ) ^ (i + 1) =
          (x : ℂ) * ∑ i ∈ range n, b (i + 1) * (x : ℂ) ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le] at h
      have h' : x * ‖∑ i ∈ range n, b (i + 1) * (x : ℂ) ^ i‖ ≤ x * (C * x ^ n) := by
        calc x * ‖∑ i ∈ range n, b (i + 1) * (x : ℂ) ^ i‖ ≤ C * x ^ (n + 1) := h
          _ = x * (C * x ^ n) := by ring
      exact le_of_mul_le_mul_left h' hx
    intro i hi
    cases i with
    | zero => exact hb0
    | succ i => exact hrest i (by omega)

/-- Taylor's formula with an `O(x^N)` remainder along the real ray `1 + x`, for a function analytic at `1`,
with the coefficients written as `iteratedDeriv m f 1 / m!`. -/
lemma taylor_bound (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 1) (N : ℕ) :
    ∃ δ A : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x ≤ δ →
      ‖f (1 + (x : ℂ)) - ∑ m ∈ range N, iteratedDeriv m f 1 / (m.factorial : ℂ) * (x : ℂ) ^ m‖ ≤
        A * x ^ N := by
  have hp := hf.hasFPowerSeriesAt
  have hO := hp.isBigO_sub_partialSum_pow N
  obtain ⟨A, hA⟩ := hO.bound
  rw [Metric.eventually_nhds_iff] at hA
  obtain ⟨ε, hε, hball⟩ := hA
  refine ⟨ε / 2, A, by linarith, fun x hx hxε => ?_⟩
  have hdist : dist (x : ℂ) 0 < ε := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.le]
    linarith
  have h := hball hdist
  simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] at h
  rw [norm_pow, norm_norm, Complex.norm_real, Real.norm_of_nonneg hx.le] at h
  exact h

/-- `TitchPlan.LaurentMatch`. -/
theorem laurentMatch : TitchPlan.LaurentMatch := by
  intro k c hk hBd
  obtain ⟨B, hB⟩ := hBd
  set G : ℂ → ℂ := fun s => zeta1 s ^ k * (1 : ℂ) / s with hG
  have hGa : AnalyticAt ℂ G 1 :=
    (((OwnerTitch.zeta1_analytic 1).pow k).mul analyticAt_const).div analyticAt_id one_ne_zero
  obtain ⟨δ, A, hδ, hT⟩ := taylor_bound G hGa k
  set g : ℕ → ℂ := fun m => iteratedDeriv m G 1 / (m.factorial : ℂ) with hgdef
  have hg : ∀ m, g m = resCoeff k (fun _ => 1) m := fun m => rfl
  set b : ℕ → ℂ := fun i =>
    (if i = 0 then 0 else g (i - 1)) - c (k - i) * ((k - i).factorial : ℂ) with hbdef
  have key : ∀ i < k + 1, b i = 0 := by
    apply poly_coeffs_zero (k + 1) b (min δ 1) (B + A) (lt_min hδ one_pos)
    intro x hx hxδ
    have hxδ' : x ≤ δ := le_trans hxδ (min_le_left _ _)
    have hx1 : x ≤ 1 := le_trans hxδ (min_le_right _ _)
    have hσ := hB (1 + x) (by linarith) (by linarith)
    have hTx := hT x hx hxδ'
    set X : ℂ := (x : ℂ) with hX
    have hX0 : X ≠ 0 := by
      rw [hX]; exact_mod_cast hx.ne'
    have hσc : (((1 + x : ℝ)) : ℂ) = 1 + X := by push_cast; rfl
    have hσ1 : (1 : ℂ) + X ≠ 1 := by
      intro h; apply hX0; linear_combination h
    have hσ0 : (1 : ℂ) + X ≠ 0 := by
      have : (0 : ℝ) < 1 + x := by linarith
      rw [← hσc]; exact_mod_cast this.ne'
    rw [hσc] at hσ
    have hsub : (1 : ℂ) + X - 1 = X := by ring
    rw [hsub] at hσ
    -- `G (1 + X) = X^k ζ(1+X)^k / (1+X)`
    have hG1 : G (1 + X) = X ^ k * (riemannZeta (1 + X) ^ k / (1 + X)) := by
      simp only [hG, zeta1, if_neg hσ1, hsub]
      rw [mul_pow]
      field_simp
    set S : ℂ := riemannZeta (1 + X) ^ k / (1 + X) -
      ∑ j ∈ range (k + 1), c j * (j.factorial : ℂ) / X ^ (j + 1) with hS
    set R : ℂ := G (1 + X) - ∑ m ∈ range k, g m * X ^ m with hR
    -- the polynomial identity
    have hpoly : ∑ i ∈ range (k + 1), b i * X ^ i = X ^ (k + 1) * S - X * R := by
      have e1 : ∑ i ∈ range (k + 1), b i * X ^ i =
          ∑ i ∈ range (k + 1), (if i = 0 then 0 else g (i - 1)) * X ^ i -
            ∑ i ∈ range (k + 1), c (k - i) * ((k - i).factorial : ℂ) * X ^ i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by simp only [hbdef]; ring)
      have e2 : ∑ i ∈ range (k + 1), (if i = 0 then 0 else g (i - 1)) * X ^ i =
          X * ∑ m ∈ range k, g m * X ^ m := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, zero_mul, add_zero]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have e3 : ∑ i ∈ range (k + 1), c (k - i) * ((k - i).factorial : ℂ) * X ^ i =
          ∑ j ∈ range (k + 1), c j * (j.factorial : ℂ) * X ^ (k - j) := by
        rw [← Finset.sum_range_reflect (fun j => c j * (j.factorial : ℂ) * X ^ (k - j)) (k + 1)]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' : i < k + 1 := Finset.mem_range.mp hi
        have h1 : k + 1 - 1 - i = k - i := by omega
        have h2 : k - (k - i) = i := by omega
        simp only [h1, h2]
      have e4 : X ^ (k + 1) * S = X * G (1 + X) -
          ∑ j ∈ range (k + 1), c j * (j.factorial : ℂ) * X ^ (k - j) := by
        rw [hS, mul_sub, Finset.mul_sum, hG1]
        congr 1
        · ring
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hj' : j < k + 1 := Finset.mem_range.mp hj
          have hpow : X ^ (k + 1) = X ^ (k - j) * X ^ (j + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          field_simp
      rw [e1, e2, e3, e4, hR]
      ring
    rw [hpoly]
    calc ‖X ^ (k + 1) * S - X * R‖ ≤ ‖X ^ (k + 1) * S‖ + ‖X * R‖ := norm_sub_le _ _
      _ = x ^ (k + 1) * ‖S‖ + x * ‖R‖ := by
          rw [norm_mul, norm_mul, norm_pow, hX, Complex.norm_real, Real.norm_of_nonneg hx.le]
      _ ≤ x ^ (k + 1) * B + x * (A * x ^ k) := by
          have hRb : ‖R‖ ≤ A * x ^ k := by
            rw [hR]
            simpa [hgdef] using hTx
          have hSb : ‖S‖ ≤ B := hσ
          gcongr
      _ = (B + A) * x ^ (k + 1) := by ring
  have hfac : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  refine ⟨?_, fun j hj => ?_⟩
  · have h0 := key 0 (by omega)
    simp only [hbdef, if_true, Nat.sub_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact h0
    · exact absurd h0 (hfac k)
  · have h0 := key (k - j) (by omega)
    have hne : k - j ≠ 0 := by omega
    have hkj : k - (k - j) = j := by omega
    have hidx : k - j - 1 = k - 1 - j := by omega
    simp only [hbdef, if_neg hne, hkj, hidx] at h0
    rw [← hg]
    exact (sub_eq_zero.mp h0).symm

end TitchLaurent1327
