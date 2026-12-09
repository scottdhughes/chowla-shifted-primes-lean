import WeightedFinite1463
import WeightedAnalysis1463
import WeightedScalar1463
import CramerWRangeProof1131
namespace WeightedMain1463
open Finset Filter SqEvalPlan WeightedFinite1463 WeightedAnalysis1463

theorem scalar_bound (s v g h u c fy fx : ℝ) (hv : 0 ≤ v) :
    |s-c*fx| ≤ |s-v*(g-h)| + v*|g-u*fy| + v*|h| + |v*u-c| * |fy| + |c| * |fy-fx| := by
  rw [WeightedScalar1463.decompose]
  calc
    _ ≤ (|(s-v*(g-h))+v*(g-u*fy)-v*h+(v*u-c)*fy|)+|c*(fy-fx)| := abs_add_le _ _
    _ ≤ (|(s-v*(g-h))+v*(g-u*fy)-v*h| + |(v*u-c)*fy|)+|c*(fy-fx)| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|(s-v*(g-h))+v*(g-u*fy)| + |v*h|)+|(v*u-c)*fy|)+|c*(fy-fx)| := by gcongr; exact abs_sub _ _
    _ ≤ (((|s-v*(g-h)| + |v*(g-u*fy)|)+|v*h|)+|(v*u-c)*fy|)+|c*(fy-fx)| := by gcongr; exact abs_add_le _ _
    _ = _ := by rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hv]

theorem main (hEval : Evaluation) (hConst : Constant) : WeightedStep := by
  intro hs hLS η ν hη hηhi hν
  obtain ⟨B,K,x0,hstep⟩ := hs η ν hη hηhi hν
  obtain ⟨C0,hLandau⟩ := hLS
  obtain ⟨C,hC,heval⟩ := hEval C0 hLandau ν hν
  let r : ℝ := -(3/4:ℝ)+η
  let c : ℝ := SqEval.Cnu ν
  let b : ℝ := max B 1
  let E : ℝ := V ν*C*A + V ν*D ν + 4*|c| + 2*|c| * (|(ν:ℝ)| + 1)
  have hV : 0 ≤ V ν := le_trans (vw_one_bound ν hν 0).1 (vw_one_bound ν hν 0).2
  have hD : 0 ≤ D ν := le_trans (abs_nonneg _) (H_bound ν 0)
  have hA : 0 ≤ A := by unfold A; positivity
  have hevRange := Real.tendsto_log_atTop.eventually
    (CramerWRangeProof1131.eventually_mul_log_le_rpow_half b)
  have hev : ∀ᶠ x : ℝ in atTop,
      |theta (bAt ν) x - c*x*Real.log x^(-(1/2:ℝ))| ≤ (K+E)*x*Real.log x^r := by
    filter_upwards [Y_eventually ν, eventually_ge_atTop x0, hevRange,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 3 (2*(ν.natAbs:ℝ)))),
      log_power_absorb r] with x hy hx0 hrange hlarge hT
    obtain ⟨hx,hxe,hye,hy4,hL,hylo,hyhi,hylog,hydiff⟩ := hy
    let L : ℝ := Real.log x
    let w : ℝ := L^b
    let y : ℝ := Y ν x
    let v : ℝ := SqModel.vw ν w 1
    let u : ℝ := SqEval.KL * UU ν w
    let T : ℝ := x*L^r
    let t : ℝ := x*L^(-1:ℝ)
    have hLp : 0 < L := by dsimp [L]; linarith
    have hwL : L ≤ w := by
      calc L = L^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ L^b := Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)
    have hwpos : 0 < w := Real.rpow_pos_of_pos hLp _
    have hw3 : 3 ≤ w := ((le_max_left _ _).trans hlarge).trans hwL
    have hcover : Covers ν w := by
      intro p hp
      have hpM := Nat.le_of_dvd (by exact mul_pos (by omega) (Int.natAbs_pos.mpr hν))
        (Nat.dvd_of_mem_primeFactors hp)
      have hpMr : (p:ℝ) ≤ 2*(ν.natAbs:ℝ) := by exact_mod_cast hpM
      exact hpMr.trans (((le_max_right _ _).trans hlarge).trans hwL)
    have hwB : Real.log x ^ B ≤ w := Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
    have hwupper : w ≤ Real.exp (Real.log x ^ (1/2:ℝ)) := by
      dsimp [w]
      rw [Real.rpow_def_of_pos hLp]
      exact Real.exp_le_exp.mpr (by simpa [L,mul_comm] using hrange)
    have hsx := hstep x hx0 w hwB hwupper
    have hprime : (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        ((Real.log (p:ℝ):ℝ):ℂ)*Mob.atInt SqModel.bC ((p:ℤ)+ν)) =
        ((theta (bAt ν) x : ℝ):ℂ) := by
      simp only [b_bridge,theta,Complex.ofReal_sum,Complex.ofReal_mul]
    rw [hprime,model_sum] at hsx
    have hyH : H ν w ((⌊x⌋₊:ℤ)+ν) = GG ν w y := by
      rw [H_eq_GG]
      congr 1
      simp [y,Y]
    rw [hyH,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hsx
    have hS : |theta (bAt ν) x-v*(GG ν w y-H ν w ν)| ≤ K*T := by
      simpa [v,T,L,r,mul_assoc] using hsx
    have hEvalX : |GG ν w y-u*F y| ≤ C*A*t := by
      have h : |GG ν w y-u*F y| ≤ C*(y*Real.log y^(-(3/2:ℝ))) := by
        simpa only [u,F,mul_assoc] using heval w y hy4
      calc
        _ ≤ C*(y*Real.log y^(-(3/2:ℝ))) := h
        _ ≤ C*(A*t) := mul_le_mul_of_nonneg_left (evaluation_scale hx hL
          ((Real.exp_pos 1).le.trans hye) hyhi hylog) hC
        _ = C*A*t := by ring
    have htT : t ≤ T := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [r]; linarith)) hx.le
    have htn : 0 ≤ t := by dsimp [t]; positivity
    have hTn : 0 ≤ T := htn.trans htT
    have hv := vw_one_bound ν hν w
    have hEv : v*|GG ν w y-u*F y| ≤ (V ν*C*A)*T := by
      calc
        _ ≤ V ν*(C*A*t) := mul_le_mul hv.2 hEvalX (abs_nonneg _) hV
        _ = (V ν*C*A)*t := by ring
        _ ≤ (V ν*C*A)*T := mul_le_mul_of_nonneg_left htT (by positivity)
    have hHv : v*|H ν w ν| ≤ (V ν*D ν)*T := by
      calc
        _ ≤ V ν*D ν := mul_le_mul hv.2 (H_bound ν w) (abs_nonneg _) hV
        _ ≤ (V ν*D ν)*T := le_mul_of_one_le_right (mul_nonneg hV hD) hT
    have hrec : 1/w ≤ L^(-1:ℝ) := by
      simpa [Real.rpow_neg_one] using one_div_le_one_div_of_le hLp hwL
    have hc0 := hConst.2.1 ν w hν hw3 hcover
    have hcoef : |v*u-c| ≤ 2*|c| * L^(-1:ℝ) := by
      have hi : SqEval.KL*SqModel.vw ν w 1*UU ν w-c = v*u-c := by dsimp [v,u]; ring
      change 0 ≤ SqEval.KL*SqModel.vw ν w 1*UU ν w-c ∧
        SqEval.KL*SqModel.vw ν w 1*UU ν w-c ≤ 2*c/w at hc0
      rw [hi] at hc0
      rw [abs_of_nonneg hc0.1]
      calc
        _ ≤ 2*c/w := hc0.2
        _ ≤ 2*|c|/w := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self c) (by norm_num)) hwpos.le
        _ = (2*|c|)*(1/w) := by ring
        _ ≤ (2*|c|)*L^(-1:ℝ) := mul_le_mul_of_nonneg_left hrec (by positivity)
    have hFy := F_bound hx.le hye hyhi
    have hConstX : |v*u-c| * |F y| ≤ (4*|c|)*T := by
      rw [abs_of_nonneg hFy.1]
      calc
        _ ≤ (2*|c| * L^(-1:ℝ))*(2*x) := mul_le_mul hcoef hFy.2 hFy.1 (by positivity)
        _ = (4*|c|)*t := by dsimp [t]; ring
        _ ≤ (4*|c|)*T := mul_le_mul_of_nonneg_left htT (by positivity)
    have hshift : |c| * |F y-F x| ≤ (2*|c| * (|(ν:ℝ)| + 1))*T := by
      have hf := (F_lipschitz hxe hye).trans (mul_le_mul_of_nonneg_left hydiff (by norm_num))
      calc
        _ ≤ |c| * (2*(|(ν:ℝ)| + 1)) := mul_le_mul_of_nonneg_left hf (abs_nonneg _)
        _ = 2*|c| * (|(ν:ℝ)| + 1) := by ring
        _ ≤ (2*|c| * (|(ν:ℝ)| + 1))*T := le_mul_of_one_le_right (by positivity) hT
    have hsum := scalar_bound (theta (bAt ν) x) v (GG ν w y) (H ν w ν) u c (F y) (F x) hv.1
    have hout : |theta (bAt ν) x-c*F x| ≤ (K+E)*T := by
      dsimp [E]
      nlinarith [hS,hEv,hHv,hConstX,hshift]
    simpa [F,T,L,mul_assoc] using hout
  obtain ⟨a,ha⟩ := eventually_atTop.mp hev
  exact ⟨K+E,a,ha⟩

end WeightedMain1463
