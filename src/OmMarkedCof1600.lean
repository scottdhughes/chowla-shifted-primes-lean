import OmModelDefs
import WCMarkedBound1278
import OmMarkedCofAlgebra1600

/-!
Local prework; no gate submission.
The unchanged WCMarkedBound1278 module is used for its generic finite-sum
inequality, weight bounds, set count, and elementary size thresholds.
The analytic assembly below is new and takes all eight reused statements as
explicit hypotheses. In particular it does not use markedBound_of.
-/

namespace OmMarkedCof1600

open Finset Filter Classical
open OmMarkedCofAlgebra1600

/-- The strengthened exceptional-set threshold, for the requested A. -/
lemma eventually_tail (κ A : ℝ) (hκ : 0 < κ) (hA : 0 < A) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      Real.log x ^ (A + 2) * Real.exp (-(Real.log x ^ κ) / 3) ≤ 1 := by
  have hM : 0 < A + 2 := by linarith
  have hsmall : ∀ᶠ t : ℝ in atTop,
      (A + 2) * Real.log t ≤ t ^ κ / 3 := by
    have h := (isLittleO_log_rpow_atTop hκ).bound
      (by positivity : (0 : ℝ) < (3 * (A + 2))⁻¹)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg ht1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at ht
    calc (A + 2) * Real.log t
        ≤ (A + 2) * ((3 * (A + 2))⁻¹ * t ^ κ) :=
          mul_le_mul_of_nonneg_left ht hM.le
      _ = t ^ κ / 3 := little_o_multiplier _ _ hM.ne'
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.eventually hsmall).and
      (eventually_ge_atTop (Real.exp 2)))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨hsmallx, hxe⟩ := hX x hx
  have hL : 0 < Real.log x := by
    have : 2 ≤ Real.log x := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) hxe
    linarith
  rw [Real.rpow_def_of_pos hL, ← Real.exp_add, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  nlinarith

set_option maxHeartbeats 1200000 in
/-- Route (B): eight explicit reused statements, followed by exactly the
three antecedents of the frozen MainMarkedCof target. -/
theorem main_of (hMT : WCPlan.MarkedTerm) (hCZ : WCPlan.CZLog)
    (hDC : WPlan.DCFacts) (hAW : WPlan.AmpW) (hCB : WPlan.CoeffBounds)
    (hTD : WPlan.TwiceDiv) (hAB : MobPlan.AmpBridge)
    (hBP : MobPlan.BandProduct) : OmModel.MainMarkedCof := by
  intro hBody2 hDCM hV C hC A hA
  obtain ⟨B, hB⟩ := hMT hBody2 C hC (A + 1) (by linarith)
  obtain ⟨D, hD⟩ := hCZ
  refine ⟨B, ?_⟩
  intro c κ θ θ' fa hc hκ hκθ hθθ' hcon hfa
  have hθ : 0 < θ := hκ.trans hκθ
  have hκ1 : κ < 1 := by linarith
  have hθ1 : θ < 1 := by linarith
  have hc1 : (1 : ℝ) ≤ c := by linarith
  obtain ⟨K0, hK0, hK⟩ := hB c κ θ θ' fa hc hκ hθ hθθ' hcon hfa
  refine ⟨K0, hK0, ?_⟩
  intro ν hν
  obtain ⟨K1, x1, h1⟩ := hK ν hν
  obtain ⟨Kt, xt, ht⟩ := hTD hDCM C fa ν κ θ c hC hfa hκ hκ1 hθ1 hc1
  obtain ⟨Cb, xb, hbp⟩ := hBP hV c κ θ hc hκ hκθ K0 1 one_pos
  obtain ⟨Xs, hs⟩ := WCMarkedBound1278.eventually_facts κ |(ν : ℝ)| hκ
  obtain ⟨Xe, he⟩ := eventually_tail κ A hκ hA
  let D' : ℝ := max D 0
  have hD' : 0 ≤ D' := le_max_right _ _
  let H : ℝ := (2 + D') * (1 + (C : ℝ) ^ K0) * |Kt|
  refine ⟨|K1| + H, max (max x1 xt) (max xb (max Xs Xe)), ?_⟩
  intro x hx y hy1 hy2 f w hf hfb hw1 hw2
  have hx1 : x1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxt : xt ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hxb : xb ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxs : Xs ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxe : Xe ≤ x := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  obtain ⟨hex, hνx, _⟩ := hs x hxs
  have htail := he x hxe
  have hx0 : 0 < x := (Real.exp_pos 2).trans_le hex
  have hxgt : 1 < x := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hL2 : 2 ≤ Real.log x := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hex
  have hL : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hνy : |(ν : ℝ)| ≤ y := hνx.trans hy1
  have hy0 : 0 ≤ y := (abs_nonneg _).trans hνy
  let I := Ioc ⌊y⌋₊ ⌊2 * y⌋₊
  let N : ℕ → ℕ := fun n => ((fa : ℤ) * (n : ℤ) + ν).toNat
  have hpos : ∀ n ∈ I, 0 < (fa : ℤ) * (n : ℤ) + ν := by
    intro n hn
    have hn1 : ⌊y⌋₊ < n := (mem_Ioc.mp hn).1
    have hyn : y < (n : ℝ) := (Nat.floor_lt hy0).mp hn1
    have hneg := neg_le_abs (ν : ℝ)
    have hfa' : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℝ) < (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by nlinarith
    exact_mod_cast this
  have hN : ∀ n ∈ I, 1 ≤ N n := by
    intro n hn
    have := hpos n hn
    dsimp [N]
    omega
  have hfloor : 0 ≤ (fa : ℤ) * (⌊y⌋₊ : ℤ) + ν := by
    have hfl : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
    have hneg := neg_le_abs (ν : ℝ)
    have hfa' : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
    have hfl0 : (0 : ℝ) ≤ (⌊y⌋₊ : ℝ) := Nat.cast_nonneg _
    have h' : (0 : ℝ) < (fa : ℝ) * (⌊y⌋₊ : ℝ) + (ν : ℝ) + 1 := by nlinarith
    have : (0 : ℤ) < (fa : ℤ) * (⌊y⌋₊ : ℤ) + ν + 1 := by exact_mod_cast h'
    omega
  have hwe : w ≤ Real.exp (Real.log x) := by
    refine hw2.trans (Real.exp_le_exp.mpr ?_)
    calc Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = Real.log x := Real.rpow_one _
  have hcz : Rough.cZ w ≤ D' * Real.log x :=
    (hD (Real.log x) w hL1 hwe).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le)
  let d : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - Cof2.Lw w n
  have hd : ∀ n ∈ I, |d n| ≤ (2 + D') * Real.log x := by
    intro n hn
    have hn2 : n ≤ ⌊2 * y⌋₊ := (mem_Ioc.mp hn).2
    have hnpos : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
    have hnr : (n : ℝ) ≤ 2 * x :=
      ((Nat.cast_le.mpr hn2).trans (Nat.floor_le (by linarith))).trans (by linarith)
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log x := by
      have hln : Real.log (n : ℝ) ≤ Real.log (2 * x) :=
        Real.log_le_log (by exact_mod_cast hnpos) hnr
      rw [Real.log_mul (by norm_num) hx0.ne'] at hln
      have := Real.log_two_lt_d9
      linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hw0 := WCMarkedBound1278.Lw_nonneg w n
    have hwle := (WCMarkedBound1278.Lw_le w n).trans hcz
    dsimp [d]
    rw [abs_le]
    constructor <;> nlinarith
  have hv := hAB.2.2.2.2 x κ θ c hxgt hκ hc1
  choose Xof hXof using fun T => (hv.2.2.2 T).1
  let PS := (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0
  have hcard : (PS.card : ℝ) ≤ Real.log x := by
    have hcount := WCMarkedBound1278.card_K_sets (MobPlan.Nstar x κ θ c) K0
    calc (PS.card : ℝ) ≤ (((MobPlan.Nstar x κ θ c + 1) ^ K0 : ℕ) : ℝ) := by exact_mod_cast hcount
      _ = ((MobPlan.Nstar x κ θ c : ℝ) + 1) ^ K0 := by push_cast; ring
      _ ≤ Real.log x ^ (1 : ℝ) := (hbp x hxb).2.2.1
      _ = Real.log x := Real.rpow_one _
  let F := fun T n => f (N n) * ((Amp.F (MobPlan.bands x κ θ c) T (N n) : ℚ) : ℂ)
  let Fb := fun T n => TypeI.Fb (Xof T) (EngineEnd.sig f) (MobPlan.gamT x κ θ c T f) (N n)
  let good := fun T n => Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (N n)
  let g := fun n => if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (N n) then
    Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) else 0
  have hg : ∀ n ∈ I, g n = ∑ T ∈ PS, F T n := by
    intro n hn
    have hat : Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) = f (N n) := by
      unfold Mob.atInt
      rw [if_pos (hpos n hn)]
    have hab := hAB.1 x κ θ c hxgt.le hc1 K0 hK0 (N n)
    have hcast := congrArg (fun a : ℚ => (a : ℂ)) hab
    push_cast at hcast
    dsimp [g, F]
    rw [hat, ← mul_sum, ← hcast]
    split_ifs <;> simp
  have hgood : ∀ T ∈ PS, ∀ n ∈ I, good T n → F T n = Fb T n := by
    intro T hT n hn hgn
    have hT1 : 1 ≤ T.card := by rw [(mem_powersetCard.mp hT).2]; exact hK0
    exact hAW.1 x κ θ c hxgt.le hc1 T (Xof T) hT1 (hXof T) f hf (N n) hgn
  have hdiff : ∀ T ∈ PS, ∀ n ∈ I, ¬ good T n →
      ‖F T n - Fb T n‖ ≤ (1 + (C : ℝ) ^ K0) * (TypeI.tau C (N n) : ℝ) := by
    intro T hT n hn hgn
    have hTc : T.card = K0 := (mem_powersetCard.mp hT).2
    have hT1 : 1 ≤ T.card := by rw [hTc]; exact hK0
    have h := hAW.2.1 x κ θ c hxgt.le hc1 T (Xof T) hT1 (hXof T) C f hC hfb (N n) (hN n hn)
    rw [hTc] at h
    exact h
  have hterm : ∀ T ∈ PS, ‖∑ n ∈ I, ((d n : ℝ) : ℂ) * Fb T n‖ ≤
      |K1| * y * Real.log x ^ (-(A + 1)) := by
    intro T hT
    have hξ : ∀ p : ℕ, ‖(if p.Prime then f p else 0)‖ ≤ (C : ℝ) := by
      intro p
      by_cases hp : p.Prime
      · rw [if_pos hp]
        have h := hfb p hp.one_lt.le
        rw [hDC.2.2.1 C p hp] at h
        exact h
      · rw [if_neg hp, norm_zero]
        exact Nat.cast_nonneg C
    have hγ : ∀ h : ℕ, 0 < h → ‖MobPlan.gamT x κ θ c T f h‖ ≤ (TypeI.tau C h : ℝ) :=
      fun h hh => hAW.2.2 x κ θ c T f (fun n => (TypeI.tau C n : ℝ)) hfb h hh
    have h := h1 x hx1 y hy1 hy2 T (Xof T) (mem_powersetCard.mp hT).2 (hXof T)
      (fun p : ℕ => if p.Prime then f p else 0) (MobPlan.gamT x κ θ c T f) w hξ hγ hw1 hw2
    rw [hCB.1 f] at h
    refine h.trans ?_
    have hp : 0 ≤ y * Real.log x ^ (-(A + 1)) := mul_nonneg hy0 (Real.rpow_nonneg hL.le _)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K1) hp]
  have hbad : ∀ T ∈ PS, ∑ n ∈ I.filter (fun n => ¬ good T n), (TypeI.tau C (N n) : ℝ) ≤
      |Kt| * y * Real.exp (-(Real.log x ^ κ) / 3) := by
    intro T hT
    refine (ht x hxt T y hy1 hy2 hfloor).trans ?_
    have hp : 0 ≤ y * Real.exp (-(Real.log x ^ κ) / 3) := mul_nonneg hy0 (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self Kt) hp]
  have hM0 : 0 ≤ (2 + D') * Real.log x := mul_nonneg (by linarith) hL.le
  have hAmp0 : 0 ≤ 1 + (C : ℝ) ^ K0 := by positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hmain := WCMarkedBound1278.core I PS d g F Fb good
    (fun n => (TypeI.tau C (N n) : ℝ)) ((2 + D') * Real.log x) (1 + (C : ℝ) ^ K0)
    (|K1| * y * Real.log x ^ (-(A + 1))) (|Kt| * y * Real.exp (-(Real.log x ^ κ) / 3))
    hM0 hAmp0 hg hgood hdiff hd hterm hbad
  have hdecay : Real.log x * Real.exp (-(Real.log x ^ κ) / 3) ≤ Real.log x ^ (-(A + 1)) := by
    have hid : Real.log x ^ (-(A + 1)) * Real.log x ^ (A + 2) = Real.log x := by
      rw [← Real.rpow_add hL, tail_exponent, Real.rpow_one]
    calc Real.log x * Real.exp (-(Real.log x ^ κ) / 3)
        = Real.log x ^ (-(A + 1)) * (Real.log x ^ (A + 2) * Real.exp (-(Real.log x ^ κ) / 3)) := by rw [← mul_assoc, hid]
      _ ≤ Real.log x ^ (-(A + 1)) * 1 :=
        mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg hL.le _)
      _ = Real.log x ^ (-(A + 1)) := mul_one _
  have hinner : 0 ≤ |K1| * y * Real.log x ^ (-(A + 1)) +
      (2 + D') * Real.log x * (1 + (C : ℝ) ^ K0) * (|Kt| * y * Real.exp (-(Real.log x ^ κ) / 3)) := by
    positivity
  have hstep : |K1| * y * Real.log x ^ (-(A + 1)) +
      (2 + D') * Real.log x * (1 + (C : ℝ) ^ K0) * (|Kt| * y * Real.exp (-(Real.log x ^ κ) / 3)) ≤
      (|K1| + H) * y * Real.log x ^ (-(A + 1)) := by
    calc _ = |K1| * y * Real.log x ^ (-(A + 1)) + H * y *
          (Real.log x * Real.exp (-(Real.log x ^ κ) / 3)) := by dsimp [H]; ring
      _ ≤ |K1| * y * Real.log x ^ (-(A + 1)) + H * y * Real.log x ^ (-(A + 1)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hdecay (mul_nonneg hH hy0))
      _ = (|K1| + H) * y * Real.log x ^ (-(A + 1)) := by ring
  change ‖∑ n ∈ I, ((d n : ℝ) : ℂ) * g n‖ ≤ _
  calc _ ≤ (PS.card : ℝ) * (|K1| * y * Real.log x ^ (-(A + 1)) +
        (2 + D') * Real.log x * (1 + (C : ℝ) ^ K0) * (|Kt| * y * Real.exp (-(Real.log x ^ κ) / 3))) := hmain
    _ ≤ Real.log x * (|K1| * y * Real.log x ^ (-(A + 1)) +
        (2 + D') * Real.log x * (1 + (C : ℝ) ^ K0) * (|Kt| * y * Real.exp (-(Real.log x ^ κ) / 3))) :=
      mul_le_mul_of_nonneg_right hcard hinner
    _ ≤ Real.log x * ((|K1| + H) * y * Real.log x ^ (-(A + 1))) :=
      mul_le_mul_of_nonneg_left hstep hL.le
    _ = (|K1| + H) * y * (Real.log x ^ (1 : ℝ) * Real.log x ^ (-(A + 1))) := by rw [Real.rpow_one]; ring
    _ = (|K1| + H) * y * Real.log x ^ (-A) := by rw [← Real.rpow_add hL, count_exponent]

end OmMarkedCof1600
