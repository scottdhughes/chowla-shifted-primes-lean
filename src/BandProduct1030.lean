import BandProductSum1030
import BandProductCountPower1030

noncomputable section
open scoped BigOperators
namespace BandPort1030

 theorem main : MobPlan.BandProduct := by
  intro hV c κ θ hc hκ hκθ K ε he
  have hc1 : 1 < c := by linarith
  obtain ⟨Lp, hLp, hp⟩ := product_bounds hV c κ θ ε K hc1 hκ hκθ he
  obtain ⟨Ls, hLs, hs⟩ := log_sum_bounds hV c κ θ hc1 hκ
  obtain ⟨Ln, hLn, hn⟩ := count_power c κ θ ε K hc1 hκθ he
  let L0 := max Lp (max Ls Ln)
  let C := max 1 (2*(Real.log c+1))
  refine ⟨C, Real.exp L0, ?_⟩
  intro x hx
  have hx0 : 0 < x := (Real.exp_pos L0).trans_le hx
  have hL0 : L0 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hpl : Lp ≤ Real.log x := (le_max_left _ _).trans hL0
  have hsl : Ls ≤ Real.log x := (le_max_left _ _).trans ((le_max_right _ _).trans hL0)
  have hnl : Ln ≤ Real.log x := (le_max_right _ _).trans ((le_max_right _ _).trans hL0)
  have hL : 1 ≤ Real.log x := hLp.trans hpl
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨?_, ?_, hn x hnl, count_error x c κ θ hc1 hκθ hL⟩
  · intro T hT
    have h1 := hp x hpl T hT 1 (Or.inl rfl)
    have h2 := hp x hpl T hT 2 (Or.inr rfl)
    constructor
    · have hh : (∏ p ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T),
          (1 - 1/(p:ℝ))) ≤ Real.log x ^ (-MobPlan.gam0 c κ θ + ε) := by
        simpa using h1
      apply hh.trans
      have hz : 0 ≤ Real.log x ^ (-MobPlan.gam0 c κ θ + ε) := Real.rpow_nonneg (by linarith) _
      nlinarith
    · have hh : (∏ p ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T),
          (1 - 2/(p:ℝ))) ≤ Real.log x ^ (-(2*MobPlan.gam0 c κ θ) + ε) := by
        simpa only [Nat.cast_ofNat, neg_mul] using h2
      apply hh.trans
      have hz : 0 ≤ Real.log x ^ (-(2*MobPlan.gam0 c κ θ) + ε) := Real.rpow_nonneg (by linarith) _
      nlinarith
  · exact (hs x hsl).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (by linarith) _))

end BandPort1030
