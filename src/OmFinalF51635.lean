import OmFinalF5Scales1635

open Finset Filter

namespace OmFinalF51635

open OmFinalPlan OmFinalF5Tools1635 OmFinalF5Scales1635

theorem f5_of (h3 : OmFinalPlan.F3) (h4 : OmFinalPlan.F4)
    (hP : CramerPlan.Params) : OmFinalPlan.F5 := by
  intro hR hV hComb a b ha hab hb
  classical
  have hdl := delta_bounds a ha
  obtain ⟨θ, θ', κ, c, hc, hκ, hκθ, hθθ', hconstraint, hgam⟩ :=
    hP (dl a/4) (by linarith) (by linarith)
  have hθ : θ < 1 := by linarith
  obtain ⟨B, K0, hK0, KM, XM, hM⟩ := hComb 3 (by norm_num) c κ θ θ'
    hc hκ hκθ hθθ' hconstraint
  obtain ⟨CU, XU, hU⟩ := h4 hR hV a b ha hab hb c κ θ hc hκ hκθ hθ hgam K0
  obtain ⟨XG, hG⟩ := eventually_atTop.mp growth
  let M := max KM 0
  let U := max CU 0
  refine ⟨B, M+2*U, max XM (max XU XG), ?_⟩
  intro x hx w hw3 hw1 hw2 J hJlo hJhi k hka hkb
  have hxM : XM ≤ x := (le_max_left _ _).trans hx
  have hxU : XU ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxG : XG ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨hx1, hL, hsmall, hupper⟩ := hG x hxG
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hα0 : 0 < al k x := ha.trans_le hka
  have hα3 : al k x ≤ 3 := hkb.trans hb.le
  have hpower : Real.log x^(-(3:ℝ)) ≤ Real.log x^(-Qf (al k x)-2*dl a) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    linarith [q_delta a (al k x) ha hα0 hα3]
  let Y := fun j : ℕ => x/(2:ℝ)^j
  let I := fun j : ℕ => Ioc ⌊Y j⌋₊ ⌊2*Y j⌋₊
  let e := fun n : ℕ => ArithmeticFunction.cardFactors (n+2)
  let v := fun n : ℕ => Amp.varpi (MobPlan.bands x κ θ c) (n+2)
  let g := fun n : ℕ => SqModel.vw 2 w (n+2)
  have hvw (n : ℕ) : 0 ≤ g n := by
    unfold g SqModel.vw
    apply mul_nonneg
    · unfold Rough.cZ
      apply prod_nonneg
      intro p hp
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      apply div_nonneg <;> linarith
    · apply prod_nonneg
      intro p hp
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
      have hi : (1:ℝ)/((p:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
  have hone (j : ℕ) (hj : j ∈ Icc 1 J) :
      |(∑ n ∈ I j, if e n = k then ArithmeticFunction.vonMangoldt n else 0) -
        ∑ n ∈ (I j).filter (fun n : ℕ => Odd n), if e n = k then g n else 0| ≤
        (M+2*U)*Y j*Real.log x^(-Qf (al k x)-2*dl a) := by
    obtain ⟨hylo, hyhi⟩ := dyadic_range x J j hx0 hL0 hJhi hj hsmall
    have hy0 : 0 < Y j := by positivity
    have hwy : w ≤ Y j := hw2.trans (hupper.trans hylo)
    have hu := hU x hxU (Y j) hylo hyhi w hw3 hwy k hka hkb
    have hm := marked_coefficient h3 (I j) (fun n => K0 ≤ v n)
      ArithmeticFunction.vonMangoldt g e k (KM*Y j*Real.log x^(-(3:ℝ))) (by
        intro z hz
        simpa only [I, Y, v, e, g, OmModel.zOm] using
          hM x hxM (Y j) hylo hyhi z w hz hw1 hw2)
    have hm' : |(∑ n ∈ I j, if K0 ≤ v n ∧ e n = k then ArithmeticFunction.vonMangoldt n else 0) -
        ∑ n ∈ (I j).filter (fun n : ℕ => Odd n), if K0 ≤ v n ∧ e n = k then g n else 0| ≤
        M*Y j*Real.log x^(-(3:ℝ)) := by
      exact hm.trans (by gcongr; exact le_max_left _ _)
    have hu1 : (∑ n ∈ I j, if v n < K0 ∧ e n = k then ArithmeticFunction.vonMangoldt n else 0) ≤
        U*Y j*Real.log x^(-Qf (al k x)-2*dl a) :=
      hu.1.trans (by gcongr; exact le_max_left _ _)
    have hu2 : (∑ n ∈ (I j).filter (fun n : ℕ => Odd n), if v n < K0 ∧ e n = k then g n else 0) ≤
        U*Y j*Real.log x^(-Qf (al k x)-2*dl a) :=
      hu.2.trans (by gcongr; exact le_max_left _ _)
    have hh := range_difference (I j) v K0 k ArithmeticFunction.vonMangoldt g e
      (fun _ => ArithmeticFunction.vonMangoldt_nonneg) hvw _ _ hm' hu1 hu2
    calc _ ≤ M*Y j*Real.log x^(-(3:ℝ)) + 2*(U*Y j*Real.log x^(-Qf (al k x)-2*dl a)) := hh
      _ ≤ M*Y j*Real.log x^(-Qf (al k x)-2*dl a) + 2*(U*Y j*Real.log x^(-Qf (al k x)-2*dl a)) := by
        gcongr
      _ = _ := by ring
  have hSL : SL x J k = ∑ j ∈ Icc 1 J,
      ∑ n ∈ I j, if e n = k then ArithmeticFunction.vonMangoldt n else 0 :=
    (Pre1630P.dyadicTile x J).2.2 ℝ _
  have hSV : SV x w J k = ∑ j ∈ Icc 1 J,
      ∑ n ∈ (I j).filter (fun n : ℕ => Odd n), if e n = k then g n else 0 := by
    unfold SV
    simp_rw [sum_filter]
    exact (Pre1630P.dyadicTile x J).2.2 ℝ _
  rw [hSL, hSV, ← sum_sub_distrib]
  calc _ ≤ ∑ j ∈ Icc 1 J,
      |(∑ n ∈ I j, if e n = k then ArithmeticFunction.vonMangoldt n else 0) -
        ∑ n ∈ (I j).filter (fun n : ℕ => Odd n), if e n = k then g n else 0| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Icc 1 J, (M+2*U)*Y j*Real.log x^(-Qf (al k x)-2*dl a) := sum_le_sum hone
    _ = ((M+2*U)*Real.log x^(-Qf (al k x)-2*dl a))*(∑ j ∈ Icc 1 J, Y j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ((M+2*U)*Real.log x^(-Qf (al k x)-2*dl a))*x := by
      apply mul_le_mul_of_nonneg_left (dyadic_sum_le x hx0.le J)
      dsimp only [M, U]
      positivity
    _ = _ := by ring


end OmFinalF51635
