import TruncRootTools1220

namespace TruncMainOne1220
open Finset Dirty TruncPlan TruncRootTools1220

theorem main (hSplit : Split) (hTail : Tail) (hPins : PlanPins) : Trunc.Main1 := by
  intro hCof C c κ θ A fa hC hc hκ hθ hθκ hA hfa
  let r := C^2-1
  let M : ℝ := A+(r : ℝ)+1
  have hAM : 0 < A+M := by dsimp [M]; positivity
  obtain ⟨K0, hK0, F0, hbase⟩ := hCof c κ θ (A+M) fa hc hκ hθ hθκ hAM hfa
  refine ⟨K0, hK0, max F0 1, ?_⟩
  intro F hF ν hν
  have hF0 : F0 ≤ F := (le_max_left _ _).trans hF
  have hF1 : 1 ≤ F := (le_max_right _ _).trans hF
  obtain ⟨K, x0, hbase⟩ := hbase F hF0 ν hν
  obtain ⟨T, x1, htail⟩ := hTail C c fa K0 ν hC (by linarith) hfa
  refine ⟨(C : ℝ)^K0* |K| + |T|,
    max x0 (max x1 (max (Real.exp (Real.exp 1)) (|(ν : ℝ)| +1))), ?_⟩
  intro x hx X hXK ξ γ g g0 hb hs hf hθ' hξ hγ hg
  have hxx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hrest := (le_max_right _ _).trans hx
  have hxx1 : x1 ≤ x := (le_max_left _ _).trans hrest
  have hrest' := (le_max_right _ _).trans hrest
  have hxlarge : Real.exp (Real.exp 1) ≤ x := (le_max_left _ _).trans hrest'
  have hxν : |(ν : ℝ)| +1 ≤ x := (le_max_right _ _).trans hrest'
  have hx0 : 0 ≤ x := (Real.exp_pos _).le.trans hxlarge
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
    g g0 hb hs hf hθ' hξ' hγ' hg
  have hhi := htail x hxx1 X hXK ξ γ g (Real.log x^M) (Real.log x)
    hb hwide hξ hγ hV hLpos.le (fun n _ => (hg.1 n).trans hL)
  have heq := hSplit X g ξ γ fa ν x C (Real.log x^M) hdis hC hV hpos
  rcases hPins with ⟨_, _, _, _, _, _, hWS, _⟩
  rw [← hWS X g ξ γ fa ν x]
  have hh := combine C X.K r A (Real.log x) x K T 1 hLpos hx0 zero_le_one
    (WS X g ξ γ fa ν x)
    (WS X g (fun p => ξ p/(C:ℂ)) (fun h => gLow (Real.log x^M) γ h/((Real.log x^M:ℝ):ℂ)) fa ν x)
    (WS X g ξ (gHigh (Real.log x^M) γ) fa ν x) heq hlo (by simpa [r, M] using hhi)
  simpa [hXK] using hh

end TruncMainOne1220
