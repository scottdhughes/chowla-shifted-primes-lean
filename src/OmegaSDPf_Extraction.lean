import OmegaSDExtractionBound

open Complex MeasureTheory
namespace OmegaSDPf_Extraction
open OmegaSDExtractionCore OmegaSDExtractionError

theorem main_of (hOrth : OmegaSDPlan.Orth) (hExp : OmegaSDPlan.ExpSeries)
    (hLaplace : OmegaSDPlan.Laplace) (hStirling : OmegaSDPlan.StirlingUpper)
    (hTaylor : OmegaSDPlan.Taylor2) : OmegaSDPlan.Extraction := by
  intro R R1 hR hRR S2 CE
  obtain ⟨CL, hLap⟩ := hLaplace
  obtain ⟨X0, hX0⟩ := large_X
  let S : ℝ := max S2 0
  let E : ℝ := max CE 0
  let D : ℝ := max CL 0
  refine ⟨Real.exp 1 * (S * D / (2 * Real.pi) + E), X0, ?_⟩
  intro X hXX a G hG hB hE k hk hkR
  obtain ⟨hX, hL, hy, hc⟩ := hX0 X hXX
  let y : ℝ := Real.log (Real.log X)
  let n : ℕ := k - 1
  let r : ℝ := (n : ℝ) / y
  let P : ℂ → ℂ := fun z => ∑ N ∈ Finset.Icc 1 ⌊X⌋₊, a N * z ^ ArithmeticFunction.cardFactors N
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hnk : n + 1 = k := by dsimp [n]; omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := div_pos hnpos hy
  have hry : r * y = n := div_mul_cancel₀ _ (ne_of_gt hy)
  have hrR : r ≤ R := by
    apply (div_le_iff₀ hy).mpr
    exact (show (n : ℝ) ≤ k by exact_mod_cast (show n ≤ k by omega)).trans hkR
  have hP : Continuous (fun t => P (circle r t)) := by
    dsimp only [P]
    apply continuous_finsetSum
    intro N hN
    exact continuous_const.mul ((continuous_circle r).pow _)
  have hB' : ∀ z : ℂ, ‖z‖ ≤ R → ‖deriv (deriv G) z‖ ≤ S :=
    fun z hz => (hB z hz).trans (le_max_left _ _)
  have hE' : ∀ z : ℂ, ‖z‖ ≤ R →
      ‖P z - (X : ℂ) * ((Real.log X : ℝ) : ℂ) ^ (z - 1) * (z * G z)‖ ≤
        E * X * Real.log X ^ (z.re - 2) := by
    intro z hz
    exact (hE z hz).trans (by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right (le_max_left CE 0) hX.le
      · positivity)
  have hLap' : ∀ m : ℕ, 1 ≤ m →
      (∫ t in (-Real.pi)..Real.pi, 2 * (1 - Real.cos t) * Real.exp ((m : ℝ) * Real.cos t)) ≤
        D * Real.exp m / (m : ℝ) ^ ((3 : ℝ) / 2) := by
    intro m hm
    exact (hLap m hm).trans (by
      apply div_le_div_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right (le_max_left CL 0) (Real.exp_pos _).le
      · positivity)
  have h := OmegaSDExtractionBound.bound hExp hStirling hTaylor
    R R1 S E D X (Real.log X) y r hR hRR (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) hX hL hy rfl hc hr hrR n hn hry hLap' P G hP hG hB' hE'
  have hcoeff := coefficient hOrth (Finset.Icc 1 ⌊X⌋₊) a ArithmeticFunction.cardFactors r hr k
  have hncast : (n : ℝ) = (k : ℝ) - 1 := by
    dsimp [n]
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  have hrid : r = ((k : ℝ) - 1) / Real.log (Real.log X) := by
    dsimp only [r, y]
    rw [hncast]
  rw [hnk] at h
  change ‖OmegaSDExtractionCore.fourier r k P - _‖ ≤ _ at h
  rw [show OmegaSDExtractionCore.fourier r k P =
      ∑ N ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun N => ArithmeticFunction.cardFactors N = k), a N
      from hcoeff, hrid] at h
  convert h using 1
  dsimp [n, y, S, E, D]
  ring
end OmegaSDPf_Extraction
