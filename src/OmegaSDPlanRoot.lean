import OmegaSDPlan

/-! Root of the plan: `OmegaSD.Main` from the five required intermediates of `OmegaSDPlan`.
For `pg lean <Main node> --uses <(i)> --uses <(ii)> --uses <(iii)> --uses <(iv)> --uses <(v)>
--file OmegaSDPlanRoot.lean --module OmegaSDPlanRoot --decl OmegaSDPlanRoot.main_of`. -/

namespace OmegaSDPlanRoot

open Finset OmegaSD OmegaSDPlan

/-- `1/Γ(z) = z/Γ(1+z)` for EVERY complex `z` (at `z = 0` both sides are `0`). -/
theorem gamma_inv_eq (z : ℂ) : (Complex.Gamma z)⁻¹ = z * (Complex.Gamma (1 + z))⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Complex.Gamma_zero]
  · rw [add_comm, Complex.Gamma_add_one z hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- The sum of `a_w` over `Ω(N) = k` is the real sum of `SDBody` over odd `N`. -/
theorem sum_aw (w X : ℝ) (k : ℕ) :
    ∑ N ∈ (Icc 1 ⌊X⌋₊).filter (fun N : ℕ => ArithmeticFunction.cardFactors N = k), aw w N =
      ((∑ N ∈ (Icc 1 ⌊X⌋₊).filter
          (fun N : ℕ => Odd N ∧ ArithmeticFunction.cardFactors N = k), hw w N : ℝ) : ℂ) := by
  unfold aw
  rw [← Finset.sum_filter, Finset.filter_filter]
  push_cast
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext N
  simp only [Finset.mem_filter]
  tauto

/-- The final combination (pure algebra). -/
theorem combine {S P V Pi Cx Cv Q W : ℝ} {g : ℂ} (hPi0 : 0 ≤ Pi) (hPi2 : Pi ≤ 2) (hP0 : 0 ≤ P)
    (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (h1 : ‖(S : ℂ) - (P : ℂ) * g‖ ≤ Cx * P * Q)
    (h2 : ‖(Pi : ℂ) * g - (V : ℂ)‖ ≤ Cv * W) :
    |Pi * S - P * V| ≤ max (2 * Cx) Cv * P * (Q + W) := by
  have e : ((Pi * S - P * V : ℝ) : ℂ) =
      (Pi : ℂ) * ((S : ℂ) - (P : ℂ) * g) + (P : ℂ) * ((Pi : ℂ) * g - (V : ℂ)) := by
    push_cast; ring
  have habs : |Pi * S - P * V| = ‖((Pi * S - P * V : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, e]
  have t0 : 0 ≤ Cx * P * Q := le_trans (norm_nonneg _) h1
  have hm1 : 2 * Cx ≤ max (2 * Cx) Cv := le_max_left _ _
  have hm2 : Cv ≤ max (2 * Cx) Cv := le_max_right _ _
  have a1 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hP0 hQ)
  have a2 := mul_le_mul_of_nonneg_right hm2 (mul_nonneg hP0 hW)
  calc ‖(Pi : ℂ) * ((S : ℂ) - (P : ℂ) * g) + (P : ℂ) * ((Pi : ℂ) * g - (V : ℂ))‖
      ≤ ‖(Pi : ℂ) * ((S : ℂ) - (P : ℂ) * g)‖ + ‖(P : ℂ) * ((Pi : ℂ) * g - (V : ℂ))‖ :=
        norm_add_le _ _
    _ = Pi * ‖(S : ℂ) - (P : ℂ) * g‖ + P * ‖(Pi : ℂ) * g - (V : ℂ)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hPi0,
          Real.norm_of_nonneg hP0]
    _ ≤ Pi * (Cx * P * Q) + P * (Cv * W) := by
        gcongr
    _ ≤ 2 * (Cx * P * Q) + P * (Cv * W) := by
        gcongr
    _ ≤ max (2 * Cx) Cv * P * (Q + W) := by
        nlinarith [a1, a2]

/-- ROOT: `OmegaSD.Main` from (i)-(v). -/
theorem main_of (h1 : Arith) (h2 : MeanValue) (h3 : Analytic) (h4 : Extraction) (h5 : Value) :
    OmegaSD.Main := by
  intro hMV R hR hR3
  obtain ⟨hId, hMaj⟩ := h1
  have hRR1 : R < (R + 3) / 2 := by linarith
  have hR13 : (R + 3) / 2 < 3 := by linarith
  have hR1pos : 0 < (R + 3) / 2 := by linarith
  obtain ⟨σ0, M, B, hσ0, hBsum, hB⟩ := hMaj ((R + 3) / 2) hR1pos hR13
  obtain ⟨Cmv, hCmv⟩ := h2 hMV ((R + 3) / 2) hR1pos σ0 M hσ0
  obtain ⟨S0, S1, S2, hS⟩ := h3 R ((R + 3) / 2) hR hRR1 hR13
  obtain ⟨Cx, X0, hX⟩ := h4 R ((R + 3) / 2) hR hRR1 S2 Cmv
  obtain ⟨Cv, hCv⟩ := h5 R hR hR3
  refine ⟨max (2 * Cx) Cv, max X0 3, ?_⟩
  intro X hX0 w hw k hk2 hkR
  have hXX0 : X0 ≤ X := le_trans (le_max_left _ _) hX0
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX0
  -- the hypotheses of (iv) for `a = aw w`, `G = Gfun w`
  have hdiff : DifferentiableOn ℂ (Gfun w) (Metric.ball 0 ((R + 3) / 2)) := (hS w hw).1
  have hG2 : ∀ ζ : ℂ, ‖ζ‖ ≤ R → ‖deriv (deriv (Gfun w)) ζ‖ ≤ S2 :=
    fun ζ hζ => ((hS w hw).2 ζ hζ).2.2
  have hP : ∀ z : ℂ, ‖z‖ ≤ R →
      ‖∑ N ∈ Icc 1 ⌊X⌋₊, aw w N * z ^ ArithmeticFunction.cardFactors N -
          (X : ℂ) * ((Real.log X : ℝ) : ℂ) ^ (z - 1) * (z * Gfun w z)‖ ≤
        Cmv * X * Real.log X ^ (z.re - 2) := by
    intro z hz
    have hz1 : ‖z‖ ≤ (R + 3) / 2 := le_trans hz hRR1.le
    have hb : ∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖bwz w z m‖ * (m : ℝ) ^ (-σ0) ≤ M := by
      intro n
      refine le_trans (Finset.sum_le_sum fun m _ => ?_) (hBsum n)
      exact mul_le_mul_of_nonneg_right (hB w hw z hz1 m) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    have key := hCmv z hz1 (bwz w z) hb X hX3
    have hsum : ∑ N ∈ Icc 1 ⌊X⌋₊, conv (dz z) (bwz w z) N =
        ∑ N ∈ Icc 1 ⌊X⌋₊, aw w N * z ^ ArithmeticFunction.cardFactors N :=
      Finset.sum_congr rfl fun N _ => hId w z N
    have hmain : F1 (bwz w z) *
          ((X : ℂ) * ((Real.log X : ℝ) : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹) =
        (X : ℂ) * ((Real.log X : ℝ) : ℂ) ^ (z - 1) * (z * Gfun w z) := by
      rw [gamma_inv_eq z, Gfun]; ring
    rw [hsum, hmain] at key
    exact key
  have hk := hX X hXX0 (aw w) (Gfun w) hdiff hG2 hP k hk2 hkR
  rw [sum_aw] at hk
  -- the range of `α = (k - 1)/y`
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hypos : 0 < Real.log (Real.log X) := by
    by_contra hneg
    have : R * Real.log (Real.log X) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hR.le (not_lt.mp hneg)
    linarith
  have hα0 : 0 ≤ ((k : ℝ) - 1) / Real.log (Real.log X) := div_nonneg (by linarith) hypos.le
  have hαR : ((k : ℝ) - 1) / Real.log (Real.log X) ≤ R := by
    rw [div_le_iff₀ hypos]; linarith
  obtain ⟨⟨hPi0, hPi2⟩, hval⟩ := hCv w hw
  have hv := hval (((k : ℝ) - 1) / Real.log (Real.log X)) hα0 hαR
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hP0 : 0 ≤ X / Real.log X * (Real.log (Real.log X) ^ (k - 1) / ((k - 1).factorial : ℝ)) :=
    mul_nonneg (div_nonneg (by linarith) hlogX.le)
      (div_nonneg (pow_nonneg hypos.le _) (Nat.cast_nonneg _))
  have hQ : 0 ≤ (k : ℝ) / Real.log (Real.log X) ^ 2 := by positivity
  have hW : 0 ≤ 1 / w := by
    have : (0 : ℝ) < w := by linarith
    positivity
  have hc := combine hPi0 hPi2 hP0 hQ hW (le_of_le_of_eq hk (by ring)) (le_of_le_of_eq hv (by ring))
  refine le_of_le_of_eq hc ?_
  ring

end OmegaSDPlanRoot
