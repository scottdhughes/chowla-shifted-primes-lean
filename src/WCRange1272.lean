import WCramPlan
import WRootWParams1234

/-! Draft: `WCPlan.RangeBound` (step (5)) from `WCPlan.MarkedBound` (3),
`WCPlan.UnmarkedBound` (4) and `WPlan.DensityTotal`, with the parameters `WRootW1234.parametersW` and the exponent
bookkeeping `WRootW1234.exponent_unmarked` (file WRootWParams1234 of the pack wmob, unchanged; its closure outside
the chain is WeightedPlan, MobPlanDefs, AmpDefs, all in the frozen closure of WCramPlan). `B = max B_(3) 1`, so
`w ≥ L^B ≥ L ≥ 3`; `w ≤ exp(L^{1/2}) ≤ x^{1/2}/2 ≤ y` for `L ≥ 16`. Gate shape: `pg lean <WCPlan.RangeBound>
--uses <WCPlan.MarkedBound> --uses <WCPlan.UnmarkedBound> --uses <WPlan.DensityTotal> --file WRootWParams1234.lean
--file WCRange1272.lean --module WCRange1272 --decl WCRange1272.rangeBound_of`. -/

namespace WCRange1272

open Finset

lemma cZ_pos (w : ℝ) : 0 < Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by
    have := (Finset.mem_filter.mp hp).2.two_le
    exact_mod_cast this
  apply div_pos <;> linarith

lemma Lw_nonneg (w : ℝ) (n : ℕ) : 0 ≤ Cof2.Lw w n := by
  unfold Cof2.Lw
  apply mul_nonneg (cZ_pos w).le
  unfold ArcsMS.RZ; split_ifs <;> norm_num

/-- `Z ≥ e^{−E0} (L/log 2)^δ` gives `L^{−1+η} ≤ e^{E0} L^{−1−δ/2+η} Z` (`δ ≥ 0`, `L ≥ 1`). -/
lemma absorb (L δ η E0 Z : ℝ) (hL : 1 ≤ L) (hδ : 0 ≤ δ)
    (hZ : Real.exp (-E0) * (L / Real.log 2) ^ δ ≤ Z) :
    L ^ (-1 + η) ≤ Real.exp E0 * (L ^ (-1 - δ / 2 + η) * Z) := by
  have hLpos : 0 < L := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hmono : L ^ δ ≤ (L / Real.log 2) ^ δ := by
    apply Real.rpow_le_rpow hLpos.le _ hδ
    rw [le_div_iff₀ hl2]
    nlinarith
  have hZ' : L ^ δ ≤ Real.exp E0 * Z := by
    have h1 := le_trans (mul_le_mul_of_nonneg_left hmono (Real.exp_pos (-E0)).le) hZ
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos E0).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have h1 : L ^ (-1 + η) ≤ L ^ (-1 - δ / 2 + η) * L ^ δ := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc L ^ (-1 + η) ≤ L ^ (-1 - δ / 2 + η) * L ^ δ := h1
    _ ≤ L ^ (-1 - δ / 2 + η) * (Real.exp E0 * Z) :=
        mul_le_mul_of_nonneg_left hZ' (Real.rpow_nonneg hLpos.le _)
    _ = Real.exp E0 * (L ^ (-1 - δ / 2 + η) * Z) := by ring

/-- `exp(L^{1/2}) ≤ e^{L/2}/2` for `L ≥ 16`. -/
lemma sqrt_small (L : ℝ) (hL : 16 ≤ L) : Real.exp (L ^ (1 / 2 : ℝ)) ≤ Real.exp (L / 2) / 2 := by
  have hs : L ^ (1 / 2 : ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
  have h4 : 4 ≤ Real.sqrt L := by
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h16]
    exact Real.sqrt_le_sqrt hL
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  have hl2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  have key : Real.sqrt L + Real.log 2 ≤ L / 2 := by nlinarith
  rw [hs]
  have h2 : Real.exp (Real.sqrt L) * 2 ≤ Real.exp (L / 2) := by
    calc Real.exp (Real.sqrt L) * 2 = Real.exp (Real.sqrt L) * Real.exp (Real.log 2) := by
          rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.sqrt L + Real.log 2) := by rw [Real.exp_add]
      _ ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr key
  linarith

theorem rangeBound_of (hMB : WCPlan.MarkedBound) (hUB : WCPlan.UnmarkedBound)
    (hDT : WPlan.DensityTotal) : WCPlan.RangeBound := by
  intro hBody2 hBrun hDCC hDCM hV C hC
  obtain ⟨B3, hB3⟩ := hMB hBody2 hDCM hV C hC
  refine ⟨max B3 1, ?_⟩
  intro E0 η fa ν hE0 hη hηh hfa hν
  obtain ⟨c, κ, θ, θ', ε, hc, hκ, _hθ, hκθ, hθθ', hθ1, _hκ1, hbudget, _hβ, hε, hεdef, hgam, hE0t⟩ :=
    WRootW1234.parametersW C E0 η hC hE0 hη hηh
  obtain ⟨K0, _hK0, hK⟩ := hB3 c κ θ θ' ε fa hc hκ hκθ hθθ' hbudget hε hfa
  obtain ⟨K3, x3, h3⟩ := hK ν hν
  obtain ⟨K4, x4, h4⟩ := hUB hBrun hDCC hV C c κ θ E0 fa ν K0 ε hC hc hκ hκθ hθ1 hE0 hfa hν hε
  refine ⟨max K3 0 * Real.exp E0 + max K4 0, max (max x3 x4) (Real.exp 16), ?_⟩
  intro x hx y hy1 hy2 F δ f w hFnn hFC hδ0 hδC hDen hf hfF hw1 hw2
  have hx3 : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx4 : x4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 16 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hxe
  have hL16 : 16 ≤ Real.log x := by
    rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) hxe
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hy0 : 0 ≤ y := le_trans (div_nonneg (Real.rpow_nonneg hxpos.le _) (by norm_num)) hy1
  -- the range of `w`
  have hwL : L ≤ w := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (max B3 1) := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
      _ ≤ w := hw1
  have hw3 : 3 ≤ w := by linarith
  have hwB3 : L ^ B3 ≤ w :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)) hw1
  have hsqx : x ^ (1 / 2 : ℝ) = Real.exp (L / 2) := by
    rw [Real.rpow_def_of_pos hxpos, hLdef]; congr 1; ring
  have hwy : w ≤ y := by
    have := sqrt_small L hL16
    rw [← hsqx] at this
    exact hw2.trans (this.trans hy1)
  have hfb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ) := fun n hn => (hfF n hn).trans (hFC n hn)
  have hA := h3 x hx3 y hy1 hy2 f w hf hfb hwB3 hw2
  have hU := h4 x hx4 y hy1 hy2 F δ f w hFnn hFC hδ0 hδC hDen hfF hw3 hwy
  -- the split `1 = 1_{ϖ ≥ K0} + 1_{ϖ < K0}`
  set v : ℕ → ℕ := fun n => Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) with hv
  set g : ℕ → ℂ := fun n => Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) with hg
  set d : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - Cof2.Lw w n with hd
  have hsum : ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * g n =
      ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * (if K0 ≤ v n then g n else 0) +
        ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * (if v n < K0 then g n else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : K0 ≤ v n
    · have h' : ¬ v n < K0 := not_lt.mpr h
      simp [h, h']
    · have h' : v n < K0 := not_le.mp h
      simp [h, h']
  -- the unmarked part, absolutely, by (4)
  have hUn : ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * (if v n < K0 then g n else 0)‖ ≤
      K4 * y * L ^ (-1 - δ * MobPlan.gam0 c κ θ + E0 * (θ - κ) / Real.log (8 * c) + ε) *
        Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ‖((d n : ℝ) : ℂ) * (if v n < K0 then g n else 0)‖ ≤
        if v n < K0 then (ArithmeticFunction.vonMangoldt n + Cof2.Lw w n) * ‖g n‖ else 0 := by
      intro n _
      have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hLw0 := Lw_nonneg w n
      by_cases h : v n < K0
      · rw [if_pos h, if_pos h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have habs : |d n| ≤ ArithmeticFunction.vonMangoldt n + Cof2.Lw w n := by
          simp only [hd]; rw [abs_le]; constructor <;> linarith
        exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      · rw [if_neg h, if_neg h]; simp
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_filter]
    exact hU
  -- the exponents
  have hZlow := hDT F δ E0 x hFnn.2.2 (by
    have : (2 : ℝ) < Real.exp 16 := by
      have := Real.add_one_le_exp (16 : ℝ); linarith
    linarith) hDen
  set Z : ℝ := Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) with hZdef
  have hZpos : 0 < Z := Real.exp_pos _
  have habs := absorb L δ η E0 Z hL1 hδ0 hZlow
  have he1 : L ^ (-1 + ε) ≤ L ^ (-1 + η) := by
    apply Real.rpow_le_rpow_of_exponent_le hL1
    rw [hεdef]; linarith
  have he2 : L ^ (-1 - δ * MobPlan.gam0 c κ θ + E0 * (θ - κ) / Real.log (8 * c) + ε) ≤
      L ^ (-1 - δ / 2 + η) := by
    apply Real.rpow_le_rpow_of_exponent_le hL1
    exact WRootW1234.exponent_unmarked C hC η δ (MobPlan.gam0 c κ θ)
      (E0 * (θ - κ) / Real.log (8 * c)) ε hη hδ0 hδC hgam hE0t hεdef
  have hp1 : 0 ≤ L ^ (-1 + ε) := Real.rpow_nonneg hLpos.le _
  have hp2 : 0 ≤ L ^ (-1 - δ * MobPlan.gam0 c κ θ + E0 * (θ - κ) / Real.log (8 * c) + ε) :=
    Real.rpow_nonneg hLpos.le _
  have hp3 : 0 ≤ L ^ (-1 - δ / 2 + η) := Real.rpow_nonneg hLpos.le _
  have hmk : ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * (if K0 ≤ v n then g n else 0)‖ ≤
      max K3 0 * Real.exp E0 * y * L ^ (-1 - δ / 2 + η) * Z := by
    calc _ ≤ K3 * y * L ^ (-1 + ε) := hA
      _ ≤ max K3 0 * y * L ^ (-1 + ε) := by
          apply mul_le_mul_of_nonneg_right _ hp1
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hy0
      _ ≤ max K3 0 * y * (Real.exp E0 * (L ^ (-1 - δ / 2 + η) * Z)) := by
          apply mul_le_mul_of_nonneg_left (he1.trans habs)
          exact mul_nonneg (le_max_right _ _) hy0
      _ = max K3 0 * Real.exp E0 * y * L ^ (-1 - δ / 2 + η) * Z := by ring
  have hun : ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * (if v n < K0 then g n else 0)‖ ≤
      max K4 0 * y * L ^ (-1 - δ / 2 + η) * Z := by
    calc _ ≤ K4 * y * L ^ (-1 - δ * MobPlan.gam0 c κ θ + E0 * (θ - κ) / Real.log (8 * c) + ε) * Z :=
          hUn
      _ ≤ max K4 0 * y * L ^ (-1 - δ * MobPlan.gam0 c κ θ + E0 * (θ - κ) / Real.log (8 * c) + ε) * Z := by
          apply mul_le_mul_of_nonneg_right _ hZpos.le
          apply mul_le_mul_of_nonneg_right _ hp2
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hy0
      _ ≤ max K4 0 * y * L ^ (-1 - δ / 2 + η) * Z := by
          apply mul_le_mul_of_nonneg_right _ hZpos.le
          exact mul_le_mul_of_nonneg_left he2 (mul_nonneg (le_max_right _ _) hy0)
  change ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * g n‖ ≤ _
  rw [hsum]
  calc _ ≤ ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * (if K0 ≤ v n then g n else 0)‖ +
        ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * (if v n < K0 then g n else 0)‖ := norm_add_le _ _
    _ ≤ max K3 0 * Real.exp E0 * y * L ^ (-1 - δ / 2 + η) * Z +
        max K4 0 * y * L ^ (-1 - δ / 2 + η) * Z := add_le_add hmk hun
    _ = (max K3 0 * Real.exp E0 + max K4 0) * y * L ^ (-1 - δ / 2 + η) * Z := by ring

end WCRange1272
