import SqModelPlan
import OwnerSqPins
import WRootWParams1234

/-!
# unit : local fit check of the root `SqModel.MainSqModel` (node n46)

The root, route steps (0), (5), (6), (7), from exactly five frozen statements, taken as hypotheses
(`pg lean n46 --uses` in this order):
* `SqPlan.MarkedRange` (5) frozen in `SqModelPlan.lean` (n74),
* `SqPlan.UnmarkedModel` (6, right) frozen in `SqModelPlan.lean` (n89),
* `WCPlan.UnmarkedBound` (6, left) frozen in `WCramPlan.lean` (n70),
* `WPlan.DyadicW` (7) frozen in `WeightedPlan.lean` (n66),
* `SqModel.VwBounds` (pin) frozen in `SqModelDefs.lean` (n48).
The thirteen hypotheses of `SqModel.MainSqModel` are its own premises; of them the proof uses `TypeIBody`, `ApBody`,
`VIn`, `T12TypeI`, `ModelTypeI`, `PrimeBounds`, `VThree`, `BTwistBody` (passed to `MarkedRange`), `BrunBody`,
`DCClass` (passed to `UnmarkedModel` and `UnmarkedBound`), `PrimeBounds` (for `c(w) ≤ C log w`), `DensityBody`,
`BSumBody`; `Trunc.DCMoment` stays unused.

Two pack files are imported (proved lemmas, no statement of a node of this stage): `OwnerSqPins`
(sqtwist_owner: `b ≥ 0`, `b ≤ 1`, `Trunc.MultNN b`) and `WRootWParams1234` (wmob: `parametersW`, step (0)).

Parameters: `B1 = 1`; `c, κ, θ, ε` from `parametersW` at `C = 1` and the `E0` of `Sq.DensityBody`; `Asv = 1` in
`MarkedRange`; `C = 1, fa = 1, K0 = 1, F = b, δ = 1/2, f = b` in `UnmarkedBound`; in `DyadicW`
`M = 2 c(w)` and `B = (|K1| + |K3| e^{Cs} + |K2|) L^{-3/4+η}`; `K = 1 + |K1| + |K3| e^{Cs} + |K2|`,
`x0 = max(x1, x2, x3, exp(16 + 96 |C_PB|))`.
-/

namespace SqRoot1424

open Finset

/-! ## Facts on `b`, `Λ_w`, `v_w`, `c(w)` -/

theorem tau_one (n : ℕ) (hn : 1 ≤ n) : (TypeI.tau 1 n : ℝ) = 1 := by
  unfold TypeI.tau
  rw [pow_one, ArithmeticFunction.zeta_apply_ne (by omega)]
  norm_num

theorem norm_bC (n : ℕ) : ‖SqModel.bC n‖ = Sq.b n := by
  unfold SqModel.bC
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (OwnerSqPins.b_nonneg n)]

theorem norm_atInt_bC_le (m : ℤ) : ‖Mob.atInt SqModel.bC m‖ ≤ 1 := by
  unfold Mob.atInt
  split_ifs
  · rw [norm_bC]; exact OwnerSqPins.lePin _
  · simp

theorem Lw_nonneg {w : ℝ} (hc : 0 ≤ Rough.cZ w) (n : ℕ) : 0 ≤ Cof2.Lw w n := by
  unfold Cof2.Lw ArcsMS.RZ
  split_ifs <;> simp [hc]

theorem Lw_le {w : ℝ} (hc : 0 ≤ Rough.cZ w) (n : ℕ) : Cof2.Lw w n ≤ Rough.cZ w := by
  unfold Cof2.Lw ArcsMS.RZ
  split_ifs <;> simp [hc]

theorem cZ_nonneg (hVB : SqModel.VwBounds) (w : ℝ) : 0 ≤ Rough.cZ w :=
  le_trans (hVB 1 w 0).1 (hVB 1 w 0).2

theorem norm_atInt_bv_le (hVB : SqModel.VwBounds) (ν : ℤ) (w : ℝ) (m : ℤ) :
    ‖Mob.atInt (SqModel.bv ν w) m‖ ≤ Rough.cZ w := by
  unfold Mob.atInt
  split_ifs
  · unfold SqModel.bv
    rw [Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨h0, h1⟩ := hVB ν w m.toNat
    have hb0 := OwnerSqPins.b_nonneg m.toNat
    have hb1 := OwnerSqPins.lePin m.toNat
    rw [abs_of_nonneg (mul_nonneg hb0 h0)]
    calc Sq.b m.toNat * SqModel.vw ν w m.toNat ≤ 1 * Rough.cZ w := mul_le_mul hb1 h1 h0 zero_le_one
      _ = Rough.cZ w := one_mul _
  · simpa using cZ_nonneg hVB w

/-- `c(w) ≤ C log w` for `w ≥ 3`, from the second part of `Cof2Plan.PrimeBounds`. -/
theorem cZ_le_log (hPB : Cof2Plan.PrimeBounds) :
    ∃ C : ℝ, ∀ w : ℝ, 3 ≤ w → Rough.cZ w ≤ C * Real.log w := by
  obtain ⟨C, hC⟩ := hPB.2
  refine ⟨C, fun w hw => ?_⟩
  have heq : Rough.cZ w = ∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    unfold Rough.cZ
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    rw [one_sub_div hp0, inv_div]
  rw [heq]
  exact hC w hw

/-! ## Growth facts for `L = log x ≥ 16 + 96 |C|` -/

theorem rpow_half_le (L : ℝ) (hL : 16 ≤ L) : L ^ (1 / 2 : ℝ) ≤ L / 4 := by
  have h0 : 0 ≤ L := by linarith
  have hs : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hnn : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg h0 _
  have h4 : 4 ≤ L ^ (1 / 2 : ℝ) := by nlinarith
  have h4' : 4 * L ^ (1 / 2 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right h4 hnn
  linarith

/-- `exp(L^{1/2}) ≤ x^{1/2}/2` for `L = log x ≥ 16`. -/
theorem exp_sqrt_le (x : ℝ) (hx : 0 < x) (hL : 16 ≤ Real.log x) :
    Real.exp (Real.log x ^ (1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) / 2 := by
  have h1 := rpow_half_le (Real.log x) hL
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hx2 : x ^ (1 / 2 : ℝ) = Real.exp (Real.log x * (1 / 2)) := Real.rpow_def_of_pos hx _
  rw [hx2, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc Real.exp (Real.log x ^ (1 / 2 : ℝ)) * 2
      = Real.exp (Real.log x ^ (1 / 2 : ℝ) + Real.log 2) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (Real.log x * (1 / 2)) := Real.exp_le_exp.mpr (by linarith)

/-- The terms `n ≤ x^{1/2}`: `2 |C| L^{1/2} x^{1/2} ≤ x L^{-3/4+η}` once `L ≥ 1` and `L ≥ 96 |C|`. -/
theorem small_le (x η C : ℝ) (hx : 0 < x) (hη : 0 < η) (hL1 : 1 ≤ Real.log x)
    (hLC : 96 * |C| ≤ Real.log x) :
    2 * |C| * Real.log x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) ≤ x * Real.log x ^ (-(3 / 4 : ℝ) + η) := by
  have hL0 : 0 < Real.log x := by linarith
  have hs0 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  have hss : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← Real.rpow_add hx]; norm_num
  have hP0 : 0 < Real.log x ^ (-(3 / 4 : ℝ) + η) := Real.rpow_pos_of_pos hL0 _
  have hsplit : Real.log x ^ (1 / 2 : ℝ) =
      Real.log x ^ ((5 / 4 : ℝ) - η) * Real.log x ^ (-(3 / 4 : ℝ) + η) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have hle2 : Real.log x ^ ((5 / 4 : ℝ) - η) ≤ Real.log x ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hexp : Real.log x ^ 3 / 48 ≤ x ^ (1 / 2 : ℝ) := by
    have h1 : x ^ (1 / 2 : ℝ) = Real.exp (Real.log x / 2) := by
      rw [Real.rpow_def_of_pos hx]; congr 1; ring
    have h2 := Real.pow_div_factorial_le_exp (Real.log x / 2) (by linarith) 3
    rw [h1]
    calc Real.log x ^ 3 / 48 = (Real.log x / 2) ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) := by
          norm_num [Nat.factorial]; ring
      _ ≤ Real.exp (Real.log x / 2) := h2
  have hCL : 2 * |C| * Real.log x ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
    have hL2 : 0 ≤ Real.log x ^ 2 := sq_nonneg _
    have hprod : 0 ≤ Real.log x ^ 2 * (Real.log x - 96 * |C|) :=
      mul_nonneg hL2 (sub_nonneg.mpr hLC)
    have : 2 * |C| * Real.log x ^ 2 ≤ Real.log x ^ 3 / 48 := by nlinarith
    linarith
  have hC0 : 0 ≤ 2 * |C| := by positivity
  calc 2 * |C| * Real.log x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)
      = 2 * |C| * Real.log x ^ ((5 / 4 : ℝ) - η) * Real.log x ^ (-(3 / 4 : ℝ) + η) *
          x ^ (1 / 2 : ℝ) := by rw [hsplit]; ring
    _ ≤ 2 * |C| * Real.log x ^ 2 * Real.log x ^ (-(3 / 4 : ℝ) + η) * x ^ (1 / 2 : ℝ) := by
        gcongr
    _ ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-(3 / 4 : ℝ) + η) * x ^ (1 / 2 : ℝ) := by
        gcongr
    _ = (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) * Real.log x ^ (-(3 / 4 : ℝ) + η) := by ring
    _ = x * Real.log x ^ (-(3 / 4 : ℝ) + η) := by rw [hss]

/-! ## The split of one dyadic range into marked and unmarked integers -/

theorem split_point (A Bv : ℂ) (P : Prop) [Decidable P] (v : ℕ) :
    A - (if P then Bv else 0) =
      ((if 1 ≤ v then A else 0) - (if P then (if 1 ≤ v then Bv else 0) else 0)) +
        (if v < 1 then A else 0) - (if P then (if v < 1 then Bv else 0) else 0) := by
  by_cases h : 1 ≤ v
  · have h' : ¬ v < 1 := by omega
    by_cases hP : P <;> simp [h, h', hP]
  · have h' : v < 1 := by omega
    by_cases hP : P <;> simp [h, h', hP]

theorem range_split (s : Finset ℕ) (A Bv : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P] (V : ℕ → ℕ) :
    ∑ n ∈ s, (A n - (if P n then Bv n else 0)) =
      (∑ n ∈ s, (if 1 ≤ V n then A n else 0) - ∑ n ∈ s.filter P, (if 1 ≤ V n then Bv n else 0)) +
        ∑ n ∈ s, (if V n < 1 then A n else 0) -
          ∑ n ∈ s, (if P n then (if V n < 1 then Bv n else 0) else 0) := by
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun n _ => split_point (A n) (Bv n) (P n) (V n))

theorem norm_sum_ite_le (s : Finset ℕ) (A : ℕ → ℂ) (Q : ℕ → Prop) [DecidablePred Q] :
    ‖∑ n ∈ s, (if Q n then A n else 0)‖ ≤ ∑ n ∈ s.filter Q, ‖A n‖ := by
  rw [← Finset.sum_filter]
  exact norm_sum_le _ _

theorem norm_sum_ite_ite_le (s : Finset ℕ) (B : ℕ → ℂ) (P Q : ℕ → Prop) [DecidablePred P]
    [DecidablePred Q] :
    ‖∑ n ∈ s, (if P n then (if Q n then B n else 0) else 0)‖ ≤ ∑ n ∈ s.filter Q, ‖B n‖ := by
  calc ‖∑ n ∈ s, (if P n then (if Q n then B n else 0) else 0)‖
      ≤ ∑ n ∈ s, ‖if P n then (if Q n then B n else 0) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, (if Q n then ‖B n‖ else 0) := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hP : P n <;> by_cases hQ : Q n <;> simp [hP, hQ]
    _ = ∑ n ∈ s.filter Q, ‖B n‖ := by rw [Finset.sum_filter]

/-- One dyadic range: the marked difference, the unmarked sieve-weighted sum and the unmarked model sum. -/
theorem range_bound (s : Finset ℕ) (A Bv : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P] (V : ℕ → ℕ)
    (X1 X2 X3 : ℝ)
    (hM : ‖∑ n ∈ s, (if 1 ≤ V n then A n else 0) -
        ∑ n ∈ s.filter P, (if 1 ≤ V n then Bv n else 0)‖ ≤ X1)
    (hL : ∑ n ∈ s.filter (fun n => V n < 1), ‖A n‖ ≤ X2)
    (hR : ∑ n ∈ s.filter (fun n => V n < 1), ‖Bv n‖ ≤ X3) :
    ‖∑ n ∈ s, (A n - (if P n then Bv n else 0))‖ ≤ X1 + X2 + X3 := by
  rw [range_split s A Bv P V]
  calc _ ≤ ‖∑ n ∈ s, (if 1 ≤ V n then A n else 0) - ∑ n ∈ s.filter P, (if 1 ≤ V n then Bv n else 0)‖ +
          ‖∑ n ∈ s, (if V n < 1 then A n else 0)‖ +
          ‖∑ n ∈ s, (if P n then (if V n < 1 then Bv n else 0) else 0)‖ := by
        refine le_trans (norm_sub_le _ _) ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ X1 + X2 + X3 := by
        gcongr
        · exact le_trans (norm_sum_ite_le s A (fun n => V n < 1)) hL
        · exact le_trans (norm_sum_ite_ite_le s Bv P (fun n => V n < 1)) hR

/-! ## The root -/

theorem root (hMR : SqPlan.MarkedRange) (hUM : SqPlan.UnmarkedModel) (hUB : WCPlan.UnmarkedBound)
    (hDy : WPlan.DyadicW) (hVB : SqModel.VwBounds) : SqModel.MainSqModel := by
  intro hTI hAp hVIn hT12 hMT hPB hBrun hDCC _hDCM hV3 hBT hDen hBS η ν hη hη2 hν
  obtain ⟨E0, hE0, hDenx⟩ := hDen
  obtain ⟨Cs, hCs⟩ := id hBS
  obtain ⟨CP, hCP⟩ := cZ_le_log hPB
  -- step (0): the parameters (`parametersW` at `C = 1`)
  obtain ⟨c, κ, θ, θ', ε, hc, hκ, _hθ, hκθ, hθθ', hθ1, _hκ1, h2θ', _hηκ, hε, hεη, hγ, hE⟩ :=
    WRootW1234.parametersW 1 E0 η le_rfl hE0 hη hη2
  have h2θ : 2 * θ + 3 * κ < 1 := by linarith
  simp only [Nat.cast_one, mul_one] at hγ
  -- step (5): the marked integers, `Asv = 1`
  obtain ⟨K1, x1, hK1⟩ :=
    hMR hTI hAp hVIn hT12 hMT hPB hV3 hBT c κ θ 1 ν hc hκ hκθ h2θ one_pos hν
  -- step (6), right: the unmarked model sum
  obtain ⟨K2, x2, hK2⟩ := hUM hBrun hDCC hBS c κ θ E0 ν hc hκ hκθ hθ1 hE0 hν
  -- step (6), left: the unmarked sieve-weighted sum, `C = 1, fa = 1, K0 = 1`
  obtain ⟨K3, x3, hK3⟩ := hUB hBrun hDCC hV3 1 c κ θ E0 1 ν 1 ε le_rfl hc hκ hκθ hθ1 hE0 le_rfl hν hε
  -- the constants
  refine ⟨1, 1 + |K1| + |K3| * Real.exp Cs + |K2|,
    max (max x1 x2) (max x3 (Real.exp (16 + 96 * |CP|))), ?_⟩
  intro x hx w hw1 hw2
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxe : Real.exp (16 + 96 * |CP|) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hLge : 16 + 96 * |CP| ≤ Real.log x := by
    rw [← Real.log_exp (16 + 96 * |CP|)]
    exact Real.log_le_log (Real.exp_pos _) hxe
  have hCP0 : 0 ≤ |CP| := abs_nonneg _
  have hL16 : 16 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hLC : 96 * |CP| ≤ Real.log x := by linarith
  have hx1' : (1 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (16 + 96 * |CP|)
    linarith
  have hx3' : (3 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (16 + 96 * |CP|)
    linarith
  rw [Real.rpow_one] at hw1
  have hw3 : (3 : ℝ) ≤ w := by linarith
  have hwpos : 0 < w := by linarith
  have hlogw : Real.log w ≤ Real.log x ^ (1 / 2 : ℝ) := by
    rw [Real.log_le_iff_le_exp hwpos]; exact hw2
  have hlogw0 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have hcZ0 : 0 ≤ Rough.cZ w := cZ_nonneg hVB w
  have hcZ : Rough.cZ w ≤ |CP| * Real.log x ^ (1 / 2 : ℝ) := by
    calc Rough.cZ w ≤ CP * Real.log w := hCP w hw3
      _ ≤ |CP| * Real.log w := mul_le_mul_of_nonneg_right (le_abs_self _) hlogw0
      _ ≤ |CP| * Real.log x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hlogw hCP0
  have hwy0 : w ≤ x ^ (1 / 2 : ℝ) / 2 := le_trans hw2 (exp_sqrt_le x hxpos hL16)
  have hDx : Weighted.Density Sq.b (1 / 2) E0 x := hDenx x
  -- the exponents
  set P := Real.log x ^ (-(3 / 4 : ℝ) + η) with hPdef
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
  have he1 : Real.log x ^ (-(1 : ℝ)) ≤ P :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have he2 : Real.log x ^ (-(1 / 2 : ℝ) - 1 / 2 * MobPlan.gam0 c κ θ +
      E0 * (θ - κ) / Real.log (8 * c)) ≤ P :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have he3 : Real.log x ^ (-1 - 1 / 2 * MobPlan.gam0 c κ θ + E0 * (θ - κ) / Real.log (8 * c) + ε) *
      Real.log x ^ (1 / 2 : ℝ) ≤ P := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hexpS : Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ)) ≤
      Real.log x ^ (1 / 2 : ℝ) * Real.exp Cs := by
    calc Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ))
        ≤ Real.exp (1 / 2 * Real.log (Real.log x) + Cs) := Real.exp_le_exp.2 (hCs x hx3')
      _ = Real.log x ^ (1 / 2 : ℝ) * Real.exp Cs := by
          rw [Real.exp_add, Real.rpow_def_of_pos hL0]
          ring_nf
  -- step (7): the dyadic assembly
  set Kc := |K1| + |K3| * Real.exp Cs + |K2| with hKc
  have hrange : ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → 2 * y ≤ x →
      ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
          (((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν) -
            (if Nat.Coprime n (2 * ν.natAbs) then Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν) else 0))‖ ≤
        (Kc * P) * y := by
    intro y hy1 hy2
    have hs0 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hypos : 0 < y := by linarith
    have hyx : y ≤ x := by linarith
    have hwy : w ≤ y := le_trans hwy0 hy1
    -- (5)
    have hM := hK1 x hx1 y hy1 hyx w hw1 hw2
    -- (6, right)
    have hR := hK2 x hx2 hDx y hy1 hyx w
    -- (6, left)
    have hLft := hK3 x hx3 y hy1 hyx Sq.b (1 / 2) SqModel.bC w OwnerSqPins.multPin
      (fun n hn => by rw [tau_one n hn]; exact OwnerSqPins.lePin n) (by norm_num) (by norm_num)
      hDx (fun n _ => (norm_bC n).le) hw3 hwy
    simp only [Nat.cast_one, one_mul] at hLft
    have hL' : ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter
          (fun n : ℕ => Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat) < 1),
          ‖((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν)‖ ≤
        K3 * y * Real.log x ^ (-1 - 1 / 2 * MobPlan.gam0 c κ θ + E0 * (θ - κ) / Real.log (8 * c) + ε) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ)) := by
      refine le_trans (Finset.sum_le_sum (fun n _ => ?_)) hLft
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Lw_nonneg hcZ0 n)]
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hsplit := range_bound (Ioc ⌊y⌋₊ ⌊2 * y⌋₊)
      (fun n => ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν))
      (fun n => Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν))
      (fun n => Nat.Coprime n (2 * ν.natAbs))
      (fun n => Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat)) _ _ _ hM hL' hR
    refine le_trans hsplit ?_
    -- the three bounds against `Kc * P * y`
    have hy0 : 0 ≤ y := hypos.le
    have hS0 : 0 ≤ Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ)) :=
      (Real.exp_pos _).le
    have hA0 : 0 ≤ Real.log x ^ (-1 - 1 / 2 * MobPlan.gam0 c κ θ +
        E0 * (θ - κ) / Real.log (8 * c) + ε) := Real.rpow_nonneg hL0.le _
    have b1 : K1 * y * Real.log x ^ (-(1 : ℝ)) ≤ |K1| * y * P := by
      calc K1 * y * Real.log x ^ (-(1 : ℝ)) ≤ |K1| * y * Real.log x ^ (-(1 : ℝ)) := by
            gcongr
            exact le_abs_self _
        _ ≤ |K1| * y * P := by gcongr
    have b2 : K3 * y * Real.log x ^ (-1 - 1 / 2 * MobPlan.gam0 c κ θ +
          E0 * (θ - κ) / Real.log (8 * c) + ε) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ)) ≤
        |K3| * Real.exp Cs * y * P := by
      calc K3 * y * Real.log x ^ (-1 - 1 / 2 * MobPlan.gam0 c κ θ +
            E0 * (θ - κ) / Real.log (8 * c) + ε) *
            Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ))
          ≤ |K3| * y * Real.log x ^ (-1 - 1 / 2 * MobPlan.gam0 c κ θ +
            E0 * (θ - κ) / Real.log (8 * c) + ε) *
            Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ)) := by
            gcongr
            exact le_abs_self _
        _ ≤ |K3| * y * Real.log x ^ (-1 - 1 / 2 * MobPlan.gam0 c κ θ +
            E0 * (θ - κ) / Real.log (8 * c) + ε) * (Real.log x ^ (1 / 2 : ℝ) * Real.exp Cs) := by
            gcongr
        _ = |K3| * Real.exp Cs * y * (Real.log x ^ (-1 - 1 / 2 * MobPlan.gam0 c κ θ +
            E0 * (θ - κ) / Real.log (8 * c) + ε) * Real.log x ^ (1 / 2 : ℝ)) := by ring
        _ ≤ |K3| * Real.exp Cs * y * P := by gcongr
    have b3 : K2 * y * Real.log x ^ (-(1 / 2 : ℝ) - 1 / 2 * MobPlan.gam0 c κ θ +
          E0 * (θ - κ) / Real.log (8 * c)) ≤ |K2| * y * P := by
      calc K2 * y * Real.log x ^ (-(1 / 2 : ℝ) - 1 / 2 * MobPlan.gam0 c κ θ +
            E0 * (θ - κ) / Real.log (8 * c))
          ≤ |K2| * y * Real.log x ^ (-(1 / 2 : ℝ) - 1 / 2 * MobPlan.gam0 c κ θ +
            E0 * (θ - κ) / Real.log (8 * c)) := by
            gcongr
            exact le_abs_self _
        _ ≤ |K2| * y * P := by gcongr
    calc _ ≤ |K1| * y * P + |K3| * Real.exp Cs * y * P + |K2| * y * P := by linarith
      _ = (Kc * P) * y := by rw [hKc]; ring
  have hsmall : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (1 / 2 : ℝ) →
      ‖((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν) -
          (if Nat.Coprime n (2 * ν.natAbs) then Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν) else 0)‖ ≤
        2 * Rough.cZ w := by
    intro n _ _
    refine le_trans (norm_sub_le _ _) ?_
    have hA : ‖((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν)‖ ≤ Rough.cZ w := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Lw_nonneg hcZ0 n)]
      calc Cof2.Lw w n * ‖Mob.atInt SqModel.bC ((n : ℤ) + ν)‖ ≤ Rough.cZ w * 1 :=
            mul_le_mul (Lw_le hcZ0 n) (norm_atInt_bC_le _) (norm_nonneg _) hcZ0
        _ = Rough.cZ w := mul_one _
    have hB : ‖(if Nat.Coprime n (2 * ν.natAbs) then Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν)
        else 0)‖ ≤ Rough.cZ w := by
      split_ifs
      · exact norm_atInt_bv_le hVB ν w _
      · simpa using hcZ0
    linarith
  have hD := hDy (fun n => ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν) -
      (if Nat.Coprime n (2 * ν.natAbs) then Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν) else 0))
    x (Kc * P) (2 * Rough.cZ w) hx1' (by linarith) hsmall hrange
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine le_trans hD ?_
  have hsm := small_le x η CP hxpos hη hL1 hLC
  have hs0 : 0 ≤ x ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hxpos _).le
  have hM' : 2 * Rough.cZ w * x ^ (1 / 2 : ℝ) ≤ x * P := by
    calc 2 * Rough.cZ w * x ^ (1 / 2 : ℝ) ≤ 2 * (|CP| * Real.log x ^ (1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) := by
          gcongr
      _ = 2 * |CP| * Real.log x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by ring
      _ ≤ x * P := hsm
  calc 2 * Rough.cZ w * x ^ (1 / 2 : ℝ) + Kc * P * x ≤ x * P + Kc * P * x := by linarith
    _ = (1 + |K1| + |K3| * Real.exp Cs + |K2|) * x * P := by rw [hKc]; ring

end SqRoot1424
