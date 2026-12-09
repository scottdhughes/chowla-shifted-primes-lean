import PsiSums1392
import PsiCoefficient1392

namespace Sol1392
open Finset

/-- Uniform character-free convolution estimate, with Hyperbola as its sole node input. -/
theorem psiCore (hHyperbola : SqTwistPlan.Hyperbola) : SqTwistPlan.PsiCore := by
  intro A hA
  let H : ℝ := (2*(A+1)) ^ (A+1)
  let Q : ℝ := (1/2 : ℝ) ^ (-(A+2))
  let T : ℝ := 2*Q*(1+(Real.log 2)⁻¹)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hT : 0 ≤ T := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [T]; positivity
  refine ⟨H+T, ?_⟩
  intro a c K B hK hB ha hc hM hcSum x hx
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hp : 0 ≤ Real.log x ^ (-A) := by positivity
  have hD0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt x * Real.sqrt x = x := by nlinarith [Real.sq_sqrt hx0]
  have hD1 : 1 ≤ Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
  have hDx : Real.sqrt x ≤ x := by nlinarith
  have hdiv : x / Real.sqrt x = Real.sqrt x := (div_eq_iff hD0.ne').mpr (by nlinarith)
  have hcut := hHyperbola a c x (Real.sqrt x) hD0
  rw [hdiv] at hcut
  have hhead : ‖∑ d ∈ Icc 1 ⌊Real.sqrt x⌋₊,
      a d * ∑ m ∈ Icc 1 ⌊x / (d : ℝ)⌋₊, c m‖ ≤ H*B*x*Real.log x ^ (-A) := by
    calc
      _ ≤ B*Real.sqrt x*Real.log x := short_sum a c B x (Real.sqrt x) hB hx hD1 hDx ha hcSum
      _ = B*(Real.sqrt x*Real.log x) := by ring
      _ ≤ B*(H*x*Real.log x ^ (-A)) := mul_le_mul_of_nonneg_left (sqrt_log_absorb A x hA hx) hB
      _ = _ := by ring
  have hcoeff : H*B + T*K ≤ (H+T)*(K+B) := coefficient_bound H T K B hH hT hK hB
  have htotal : H*B*x*Real.log x ^ (-A) + T*K*x*Real.log x ^ (-A) ≤
      (H+T)*(K+B)*x*Real.log x ^ (-A) := by
    calc
      _ = (H*B+T*K)*x*Real.log x ^ (-A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hx0) hp
  by_cases hsmall : x < 4
  · have hD2 : Real.sqrt x < 2 := by nlinarith [Real.sqrt_nonneg x]
    have hfloor : ⌊Real.sqrt x⌋₊ = 1 := by
      apply (Nat.floor_eq_iff hD0.le).mpr
      constructor
      · simpa only [Nat.cast_one] using hD1
      · convert hD2 using 1 <;> norm_num
    have hc1 : c 1 = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hc 1) (norm_nonneg _))
    have htail0 : (∑ m ∈ Icc 1 ⌊Real.sqrt x⌋₊, c m *
        (∑ d ∈ Icc 1 ⌊x/(m : ℝ)⌋₊, a d - ∑ d ∈ Icc 1 ⌊Real.sqrt x⌋₊, a d)) = 0 := by
      simp [hfloor, hc1]
    rw [hcut, htail0, add_zero]
    exact hhead.trans ((le_add_of_nonneg_right (by positivity)).trans htotal)
  · have hx4 : 4 ≤ x := le_of_not_gt hsmall
    have hD2 : 2 ≤ Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
    have htail := tail_sum a c K x (Real.sqrt x) (A+2) hK hx hD2 hsq (by linarith) hc hM
    have hpow : Real.log (Real.sqrt x) ^ (-(A+2)) * (Real.log x)^2 = Q*Real.log x ^ (-A) := by
      rw [Real.log_sqrt hx0]
      have he : Real.log x / 2 = (1/2 : ℝ)*Real.log x := by ring
      rw [he, Real.mul_rpow (by norm_num) hL.le]
      calc
        _ = Q * (Real.log x ^ (-(A+2)) * Real.log x ^ (2 : ℝ)) := by
          rw [Real.rpow_two]; dsimp [Q]; ring
        _ = Q * Real.log x ^ (-(A+2)+(2:ℝ)) := by rw [Real.rpow_add hL]
        _ = Q * Real.log x ^ (-A) := by congr 2; ring
    have htail' : ‖∑ m ∈ Icc 1 ⌊Real.sqrt x⌋₊, c m *
        (∑ d ∈ Icc 1 ⌊x/(m : ℝ)⌋₊, a d - ∑ d ∈ Icc 1 ⌊Real.sqrt x⌋₊, a d)‖ ≤
        T*K*x*Real.log x ^ (-A) := by
      calc
        _ ≤ 2*K*x*(Real.log (Real.sqrt x) ^ (-(A+2))) * (1+(Real.log 2)⁻¹) * (Real.log x)^2 := htail
        _ = (2*K*x*(1+(Real.log 2)⁻¹)) * (Real.log (Real.sqrt x) ^ (-(A+2)) * (Real.log x)^2) := by ring
        _ = T*K*x*Real.log x ^ (-A) := by rw [hpow]; dsimp [T]; ring
    rw [hcut]
    exact (norm_add_le _ _).trans ((add_le_add hhead htail').trans htotal)

end Sol1392
