import SqEvalPlan

/-!
Local root assembly. The three hypotheses below are exactly the
plan interfaces; no proof of a hand derivation or additional pin is imported.
-/

namespace SqEvalRoot1457

open Filter

theorem bAt_nonneg (ν : ℤ) (p : ℕ) : 0 ≤ SqEvalPlan.bAt ν p := by
  unfold SqEvalPlan.bAt Sq.b
  split_ifs <;> norm_num

/-- A threshold sufficient to absorb a bounded count correction. -/
theorem eventually_log_sq_le : ∃ T : ℝ, ∀ x : ℝ, T ≤ x → Real.log x ^ 2 ≤ x := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have h : ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 ≤ x := by
    filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg (sq_nonneg (Real.log x)),
      abs_of_nonneg hx0, one_mul] using hx
  exact eventually_atTop.1 h

/-- The plan statements suffice for every positive real eta in the target. -/
theorem root_of (hb : SqEvalPlan.Bridge) (hw : SqEvalPlan.WeightedStep)
    (hp : SqEvalPlan.PartialSum) : SqEval.MainSqEval := by
  intro hs hl η ν hη hν
  let δ : ℝ := min η (1 / 4)
  have hδ : 0 < δ := lt_min hη (by norm_num)
  have hδη : δ ≤ η := min_le_left _ _
  have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨K, x0, hweighted⟩ := hw hs hl δ ν hδ hδhalf hν
  obtain ⟨K', x1, hpartial⟩ := hp (SqEvalPlan.bAt ν) (SqEval.Cnu ν) δ K x0
    (fun p _ => bAt_nonneg ν p) hδ hδhalf hweighted
  obtain ⟨T, hT⟩ := eventually_log_sq_le
  refine ⟨|K'| + 1, max x1 (max T (Real.exp 1)), ?_⟩
  intro x hx
  have hx1 : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hxT : T ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxe : Real.exp 1 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  have hpowpos : 0 ≤ Real.log x ^ (-(7 / 4 : ℝ) + η) := Real.rpow_nonneg (le_of_lt hlogpos) _
  have hmono : Real.log x ^ (-(7 / 4 : ℝ) + δ) ≤
      Real.log x ^ (-(7 / 4 : ℝ) + η) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have hbound : 1 ≤ x * Real.log x ^ (-(7 / 4 : ℝ) + η) := by
    have hnegative : Real.log x ^ (-2 : ℝ) ≤
        Real.log x ^ (-(7 / 4 : ℝ) + η) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    calc
      1 = Real.log x ^ (2 : ℝ) * Real.log x ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hlogpos]
        norm_num
      _ ≤ Real.log x ^ (2 : ℝ) * Real.log x ^ (-(7 / 4 : ℝ) + η) :=
        mul_le_mul_of_nonneg_left hnegative (Real.rpow_nonneg (le_of_lt hlogpos) _)
      _ ≤ x * Real.log x ^ (-(7 / 4 : ℝ) + η) := by
        exact mul_le_mul_of_nonneg_right (by simpa only [Real.rpow_two] using hT x hxT)
          hpowpos
  have hpartial' :
      |SqEvalPlan.primeSum (SqEvalPlan.bAt ν) x -
          SqEval.Cnu ν * x * Real.log x ^ (-(3 / 2 : ℝ))| ≤
        |K'| * x * Real.log x ^ (-(7 / 4 : ℝ) + η) := by
    calc
      _ ≤ K' * x * Real.log x ^ (-(7 / 4 : ℝ) + δ) := hpartial x hx1
      _ ≤ |K'| * x * Real.log x ^ (-(7 / 4 : ℝ) + δ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self K') (le_of_lt hxpos))
          (Real.rpow_nonneg (le_of_lt hlogpos) _)
      _ ≤ |K'| * x * Real.log x ^ (-(7 / 4 : ℝ) + η) :=
        mul_le_mul_of_nonneg_left hmono (mul_nonneg (abs_nonneg _) (le_of_lt hxpos))
  have hcorrection :
      |(if ν < 0 ∧ ν.natAbs.Prime ∧ ν.natAbs ≤ ⌊x⌋₊ then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  rw [hb.1 ν x]
  calc
    _ = |(SqEvalPlan.primeSum (SqEvalPlan.bAt ν) x -
          SqEval.Cnu ν * x * Real.log x ^ (-(3 / 2 : ℝ))) +
          (if ν < 0 ∧ ν.natAbs.Prime ∧ ν.natAbs ≤ ⌊x⌋₊ then (1 : ℝ) else 0)| := by
      congr 1
      ring
    _ ≤ |SqEvalPlan.primeSum (SqEvalPlan.bAt ν) x -
          SqEval.Cnu ν * x * Real.log x ^ (-(3 / 2 : ℝ))| +
          |(if ν < 0 ∧ ν.natAbs.Prime ∧ ν.natAbs ≤ ⌊x⌋₊ then (1 : ℝ) else 0)| :=
      abs_add_le _ _
    _ ≤ |K'| * x * Real.log x ^ (-(7 / 4 : ℝ) + η) + 1 :=
      add_le_add hpartial' hcorrection
    _ ≤ |K'| * x * Real.log x ^ (-(7 / 4 : ℝ) + η) +
          x * Real.log x ^ (-(7 / 4 : ℝ) + η) := add_le_add le_rfl hbound
    _ = (|K'| + 1) * x * Real.log x ^ (-(7 / 4 : ℝ) + η) := by ring

end SqEvalRoot1457
