import SqTwistPlan

/-!
# Root of `Sq.MainTwist` (node n4 of SqTwist) from the nodes n3 `Sq.MainPsi`, n26
# `SqTwistPlan.LamIdentity`, n27 `SqTwistPlan.MeanFromLam`, n29 `SqTwistPlan.LamPrimeSum`

Given `SWIK` and `A > 0`: `PsiBody` from n3; `a = max A 1 ≥ 1`; `C3` from n29 at the exponent `a + 1`; `Ca` from
n27 at `a`; the constant is `max Ca 0 * max C3 1 * (log 2)^(A − a)`, chosen before `q`, `χ`, `Y`. For `q ≥ 1`,
admissible `χ` and `Y ≥ 2`: apply n27 with `f = b χ`, `lam = SqTwistPlan.lam χ`, `M0 = max C3 1 * q ≥ 1`
(`|f| ≤ 1` since `b ∈ {0, 1}` and `‖χ n‖ ≤ 1`; `|lam| ≤ 2Λ` and the identity are items (iv), (v) of n26; the prime
sum bound is n29 with `C3 ≤ max C3 1`). Finally `(log Y)^(−a) ≤ (log 2)^(A − a) (log Y)^(−A)` for `Y ≥ 2`
(`A − a ≤ 0`, `log Y ≥ log 2 > 0`).
-/

namespace Fable1394Root

open Finset

theorem mainTwist_of (h3 : Sq.MainPsi) (h26 : SqTwistPlan.LamIdentity)
    (h27 : SqTwistPlan.MeanFromLam) (h29 : SqTwistPlan.LamPrimeSum) : Sq.MainTwist := by
  intro hSW
  have hPsi : Sq.PsiBody := h3 hSW
  intro A hA
  have ha1 : 1 ≤ max A 1 := le_max_right A 1
  have hAa : A ≤ max A 1 := le_max_left A 1
  obtain ⟨C3, hC3⟩ := h29 hPsi (max A 1 + 1) (by linarith)
  obtain ⟨Ca, hCa⟩ := h27 (max A 1) ha1
  refine ⟨max Ca 0 * max C3 1 * Real.log 2 ^ (A - max A 1), ?_⟩
  intro q χ hq hadm Y hY
  obtain ⟨_, _, _, hid4, hid5⟩ := h26 q χ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hC31 : (1 : ℝ) ≤ max C3 1 := le_max_right _ _
  have hM0ge : (1 : ℝ) ≤ max C3 1 * (q : ℝ) := by nlinarith
  have hf : ∀ n : ℕ, ‖((Sq.b n : ℝ) : ℂ) * χ n‖ ≤ 1 := by
    intro n
    rw [norm_mul, Complex.norm_real]
    have hb : ‖Sq.b n‖ ≤ 1 := by
      unfold Sq.b
      split_ifs <;> simp
    have hc : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    calc ‖Sq.b n‖ * ‖χ (n : ZMod q)‖ ≤ 1 * 1 := mul_le_mul hb hc (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsum : ∀ t : ℝ, 2 ≤ t → ‖∑ d ∈ Icc 1 ⌊t⌋₊, SqTwistPlan.lam χ d‖ ≤
      (max C3 1 * (q : ℝ)) * t * Real.log t ^ (-(max A 1 + 1)) := by
    intro t ht
    have h := hC3 q χ hq hadm t ht
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hpos : 0 ≤ (q : ℝ) * t * Real.log t ^ (-(max A 1 + 1)) := by
      have h1 : 0 ≤ (q : ℝ) := by positivity
      have h2 : 0 ≤ t := by linarith
      have h3' : 0 ≤ Real.log t ^ (-(max A 1 + 1)) := Real.rpow_nonneg hlt.le _
      exact mul_nonneg (mul_nonneg h1 h2) h3'
    calc ‖∑ d ∈ Icc 1 ⌊t⌋₊, SqTwistPlan.lam χ d‖
        ≤ C3 * (q : ℝ) * t * Real.log t ^ (-(max A 1 + 1)) := h
      _ = C3 * ((q : ℝ) * t * Real.log t ^ (-(max A 1 + 1))) := by ring
      _ ≤ max C3 1 * ((q : ℝ) * t * Real.log t ^ (-(max A 1 + 1))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
      _ = (max C3 1 * (q : ℝ)) * t * Real.log t ^ (-(max A 1 + 1)) := by ring
  have hmain := hCa (fun n => ((Sq.b n : ℝ) : ℂ) * χ n) (SqTwistPlan.lam χ) (max C3 1 * (q : ℝ))
    hM0ge hf hid4 hid5 hsum Y hY
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogY : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hlogYpos : 0 < Real.log Y := lt_of_lt_of_le hlog2 hlogY
  have hrpow : Real.log Y ^ (-(max A 1)) ≤ Real.log 2 ^ (A - max A 1) * Real.log Y ^ (-A) := by
    have e : Real.log Y ^ (-(max A 1)) = Real.log Y ^ (A - max A 1) * Real.log Y ^ (-A) := by
      rw [← Real.rpow_add hlogYpos]
      ring_nf
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlogYpos.le _)
    exact Real.rpow_le_rpow_of_nonpos hlog2 hlogY (by linarith)
  have hY0 : 0 ≤ Y := by linarith
  have hM0 : 0 ≤ max C3 1 * (q : ℝ) := by linarith
  have hX : 0 ≤ max C3 1 * (q : ℝ) * Y * Real.log Y ^ (-(max A 1)) :=
    mul_nonneg (mul_nonneg hM0 hY0) (Real.rpow_nonneg hlogYpos.le _)
  have hCa0 : 0 ≤ max Ca 0 := le_max_right _ _
  calc ‖∑ N ∈ Icc 1 ⌊Y⌋₊, ((Sq.b N : ℝ) : ℂ) * χ N‖
      ≤ Ca * (max C3 1 * (q : ℝ)) * Y * Real.log Y ^ (-(max A 1)) := hmain
    _ = Ca * (max C3 1 * (q : ℝ) * Y * Real.log Y ^ (-(max A 1))) := by ring
    _ ≤ max Ca 0 * (max C3 1 * (q : ℝ) * Y * Real.log Y ^ (-(max A 1))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hX
    _ ≤ max Ca 0 * (max C3 1 * (q : ℝ) * Y * (Real.log 2 ^ (A - max A 1) * Real.log Y ^ (-A))) := by
        apply mul_le_mul_of_nonneg_left _ hCa0
        exact mul_le_mul_of_nonneg_left hrpow (mul_nonneg hM0 hY0)
    _ = max Ca 0 * max C3 1 * Real.log 2 ^ (A - max A 1) * (q : ℝ) * Y * Real.log Y ^ (-A) := by ring

end Fable1394Root
