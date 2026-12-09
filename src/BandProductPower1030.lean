import BandProductUniform1030
import BandProductAlgebra1030

noncomputable section
open scoped BigOperators

namespace BandPort1030.PowerLocal

theorem power (hV3 : Mob.VThree) : PowerStatement := by
  intro c κ θ loss K hc hκ hκθ hloss
  let A : ℝ := Real.log (8 * c)
  let b : ℝ := Real.log c
  let d : ℝ := θ - κ
  let eps : ℝ := min (b / 2) (loss * A / (4 * d))
  have hA : 0 < A := CountLocal.log_ratio_pos c hc
  have hb : 0 < b := Real.log_pos hc
  have hd : 0 < d := sub_pos.mpr hκθ
  have heps : 0 < eps := lt_min (by positivity) (by positivity)
  have hepsb : eps < b := (min_le_left _ _).trans_lt (by linarith)
  have hepscap : eps ≤ loss * A / (4 * d) := min_le_right _ _
  have hmargin : eps * d / A ≤ loss / 4 := by
    have hcap := (le_div_iff₀ (by positivity : 0 < 4 * d)).mp hepscap
    apply (div_le_iff₀ hA).mpr
    nlinarith
  obtain ⟨L1, hL1, hlarge⟩ := UniformLocal.uniform hV3 c κ θ eps K hc hκ hκθ heps hepsb
  let z : ℝ := (K : ℝ) + rho c
  let B : ℝ := Real.exp (4 * b * z / loss)
  let L0 : ℝ := max L1 B
  refine ⟨L0, hL1.trans (le_max_left _ _), ?_⟩
  intro L hLL0
  have hLL1 : L1 ≤ L := (le_max_left _ _).trans hLL0
  have hLB : B ≤ L := (le_max_right _ _).trans hLL0
  have hL : 1 ≤ L := hL1.trans hLL1
  have hL0 : 0 < L := by linarith
  have hu : 0 ≤ Real.log L := Real.log_nonneg hL
  have hN := hlarge L hLL1
  refine ⟨hN.1, ?_⟩
  intro T hT hTK r hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr2 : (r : ℝ) ≤ 2 := by rcases hr with rfl | rfl <;> norm_num
  have hz : 0 ≤ z := by
    dsimp [z, rho]
    exact add_nonneg (Nat.cast_nonneg K) (div_nonneg hb.le hA.le)
  have hconst : (r : ℝ) * (b-eps) * z ≤ (loss / 2) * Real.log L := by
    have hlog : 4 * b * z / loss ≤ Real.log L :=
      (Real.le_log_iff_exp_le hL0).mpr hLB
    have hlog' := (div_le_iff₀ hloss).mp hlog
    have hrh : (r : ℝ) * (b-eps) ≤ 2*b := by
      have hh : 0 ≤ b-eps := by linarith
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2-(r : ℝ)) hh,
        mul_nonneg hr0 heps.le]
    have hzmul := mul_le_mul_of_nonneg_right hrh hz
    nlinarith
  have hrslope : (r : ℝ) * eps * d / A ≤ loss / 2 := by
    have hm := mul_le_mul_of_nonneg_left hmargin hr0
    have hrhalf : (r : ℝ) * (loss/4) ≤ loss/2 := by nlinarith
    calc
      _ = (r : ℝ) * (eps*d/A) := by ring
      _ ≤ (r : ℝ) * (loss/4) := hm
      _ ≤ _ := hrhalf
  have hcount : d * Real.log L / A - rho c ≤ (count c κ θ L : ℝ) :=
    (Core.count_lower c κ θ L).le
  have hexp := Algebra.exponent_bound (r : ℝ) b eps d A (Real.log L) (K : ℝ)
    (rho c) (count c κ θ L : ℝ) hr0 (by linarith) hcount
  have hfinal : -(r : ℝ) * (b-eps) * ((count c κ θ L : ℝ)-(K : ℝ)) ≤
      (-(r : ℝ) * gamma c κ θ + loss) * Real.log L := by
    have hslope := mul_le_mul_of_nonneg_right hrslope hu
    have hgamma : -(r : ℝ)*d*b/A = -(r : ℝ)*gamma c κ θ := by
      dsimp [gamma, d, b, A]
      ring
    rw [hgamma] at hexp
    change -(r : ℝ) * (b-eps) * ((count c κ θ L : ℝ)-(K : ℝ)) ≤
      (-(r : ℝ) * gamma c κ θ + loss) * Real.log L
    change (r : ℝ)*(b-eps)*((K : ℝ)+rho c) ≤ (loss/2)*Real.log L at hconst
    nlinarith
  have hf := (hN.2 T hT hTK r hr).2
  have hbase : Real.exp (eps - b) = Real.exp eps / c := by
    dsimp [b]
    rw [Real.exp_sub, Real.exp_log (by linarith : 0 < c)]
  calc
    _ ≤ (Real.exp eps / c) ^ (r * (count c κ θ L-K)) := hf
    _ = Real.exp (-(r : ℝ)*(b-eps)*((count c κ θ L : ℝ)-(K : ℝ))) := by
      rw [← hbase, ← Real.exp_nat_mul]
      congr 1
      rw [Nat.cast_mul, Nat.cast_sub hN.1]
      ring
    _ ≤ Real.exp ((-(r : ℝ)*gamma c κ θ+loss)*Real.log L) := Real.exp_le_exp.mpr hfinal
    _ = _ := by rw [Real.rpow_def_of_pos hL0]; congr 1; ring

end BandPort1030.PowerLocal
