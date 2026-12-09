import OmFinalPlan
import OmFinalProducts1626

namespace OmFinalF71635

theorem gamma_bounds (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a ≤ 3) :
    0 < Real.Gamma (1 + a) ∧ Real.Gamma (1 + a) ≤ 6 := by
  refine ⟨Real.Gamma_pos_of_pos (by linarith), ?_⟩
  have hc := Real.convexOn_Gamma.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (4 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 1 - a / 3 by linarith)
    (show 0 ≤ a / 3 by positivity)
    (show (1 - a / 3) + a / 3 = 1 by ring)
  have hg4 : Real.Gamma 4 = 6 := by
    convert Real.Gamma_nat_eq_factorial 3 using 1 <;> norm_num
  rw [smul_eq_mul, smul_eq_mul,
    show (1 - a / 3) * 1 + a / 3 * 4 = 1 + a by ring,
    Real.Gamma_one, hg4, smul_eq_mul, smul_eq_mul] at hc
  linarith

/-- Uses the already supplied direct proof of GConvPin, with no extra hypothesis. -/
theorem f7 : OmFinalPlan.F7 := by
  refine ⟨⟨112 * Real.exp 28, Real.exp (-28) / 32, by positivity, ?_⟩,
    gamma_bounds⟩
  intro a ha0 ha3
  exact ⟨OmFinalProducts1626.G_lower a ha0 ha3,
    fun w hw => OmFinalProducts1626.Gw_sub_G_bound w a hw ha0 ha3⟩


end OmFinalF71635
