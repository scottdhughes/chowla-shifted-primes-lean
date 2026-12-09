import TruncRootTools1220

namespace TruncMainTwo1220
open Finset Dirty TruncPlan TruncRootTools1220

theorem main (hSplit : Split) (hTail : Tail) (hPins : PlanPins) (hCZ : CZLog) : Trunc.Main2 := by
  intro hCof C hC A hA
  let r := C^2-1
  let M : ℝ := A+(r : ℝ)+1
  have hAM : 0 < A+M := by dsimp [M]; positivity
  obtain ⟨B, hbase⟩ := hCof (A+M) hAM
  refine ⟨B, ?_⟩
  intro c κ θ fa hc hκ hθ hθκ hfa
  obtain ⟨K0, hK0, F0, hbase⟩ := hbase c κ θ fa hc hκ hθ hθκ hfa
  refine ⟨K0, hK0, max F0 1, ?_⟩
  intro F hF ν hν
  have hF0 : F0 ≤ F := (le_max_left _ _).trans hF
  have hF1 : 1 ≤ F := (le_max_right _ _).trans hF
  obtain ⟨K, x0, hbase⟩ := hbase F hF0 ν hν
  obtain ⟨T, x1, htail⟩ := hTail C c fa K0 ν hC (by linarith) hfa
  obtain ⟨G, hG, hweight⟩ := model_weight hCZ
  refine ⟨(C : ℝ)^K0* |K| + |T| *G,
    max x0 (max x1 (max (Real.exp (Real.exp 1)) (|(ν : ℝ)| +1))), ?_⟩
  intro x hx X hXK ξ γ w hb hs hf hθ' hξ hγ hwlo hwhi
  have hxx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hrest := (le_max_right _ _).trans hx
  have hxx1 : x1 ≤ x := (le_max_left _ _).trans hrest
  have hrest' := (le_max_right _ _).trans hrest
  have hxlarge : Real.exp (Real.exp 1) ≤ x := (le_max_left _ _).trans hrest'
  have hxν : |(ν : ℝ)| +1 ≤ x := (le_max_right _ _).trans hrest'
  have hx0 : 0 ≤ x := (Real.exp_pos _).le.trans hxlarge
  have hxexp : Real.exp 1 ≤ x := (Real.exp_le_exp.mpr (Real.one_le_exp_iff.mpr (by norm_num))).trans hxlarge
  obtain ⟨hL, hLL⟩ := large_parameters x F hF1 hxlarge
  have hLpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL
  have hwide : ∀ i, Real.log 2 ≤ X.w i := fun i => hLL.trans (hf i)
  have hw0 : ∀ i, 0 ≤ X.w i := fun i => (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans (hwide i)
  have hdis := disjoint_bands X c hc hw0 hb hs
  have hpos := positive_affine fa ν x hfa hxν
  have hV : 0 < Real.log x^M := Real.rpow_pos_of_pos hLpos _
  obtain ⟨hξ', hγ'⟩ := normalized C hC (Real.log x^M) hV ξ γ hξ
  have hlo := hbase x hxx0 X hXK
    (fun p => ξ p/(C:ℂ)) (fun h => gLow (Real.log x^M) γ h/((Real.log x^M:ℝ):ℂ))
    w hb hs hf hθ' hξ' hγ' hwlo hwhi
  let ω : ℕ → ℂ := fun n => (((ArithmeticFunction.vonMangoldt n-Cof2.Lw w n : ℝ)) : ℂ)
  have hω : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, ‖ω n‖ ≤ G*Real.log x := hweight x κ w hxexp hκ hwhi
  have hhi := htail x hxx1 X hXK ξ γ ω (Real.log x^M) (G*Real.log x)
    hb hwide hξ hγ hV (mul_nonneg hG hLpos.le) hω
  have heq := hSplit X ω ξ γ fa ν x C (Real.log x^M) hdis hC hV hpos
  rcases hPins with ⟨_, _, _, _, _, _, _, hWS⟩
  rw [← hWS X ξ γ fa ν x w]
  have hh := combine C X.K r A (Real.log x) x K T G hLpos hx0 hG
    (WS X ω ξ γ fa ν x)
    (WS X ω (fun p => ξ p/(C:ℂ)) (fun h => gLow (Real.log x^M) γ h/((Real.log x^M:ℝ):ℂ)) fa ν x)
    (WS X ω ξ (gHigh (Real.log x^M) γ) fa ν x) heq hlo (by simpa [r, M] using hhi)
  simpa [hXK, ω] using hh

end TruncMainTwo1220
