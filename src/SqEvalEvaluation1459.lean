import SqEvalPlan

namespace SqEvalEvaluation1459

open Finset

noncomputable def A : ℝ := (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ))
noncomputable def B : ℝ := (6 : ℝ) ^ (3 / 2 : ℝ)
noncomputable def R : ℝ := Real.log 4 ^ (-(1 / 2 : ℝ))

theorem A_nonneg : 0 ≤ A := by unfold A; positivity
theorem B_nonneg : 0 ≤ B := by unfold B; positivity
theorem R_nonneg : 0 ≤ R := by unfold R; positivity

theorem power_bound {L v : ℝ} (hL : 0 < L) (hv : L / 2 ≤ v) :
    v ^ (-(3 / 2 : ℝ)) ≤ A * L ^ (-(3 / 2 : ℝ)) := by
  calc
    _ ≤ (L / 2) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hv (by norm_num)
    _ = A * L ^ (-(3 / 2 : ℝ)) := by
      rw [show L / 2 = (1 / 2 : ℝ) * L by ring,
        Real.mul_rpow (by norm_num) hL.le]
      rfl

theorem shift_bound {L v : ℝ} (hL : 0 < L) (hv : L / 2 ≤ v) (hvL : v ≤ L) :
    |v ^ (-(1 / 2 : ℝ)) - L ^ (-(1 / 2 : ℝ))| ≤
      A * L ^ (-(3 / 2 : ℝ)) * (L - v) := by
  have hd : ∀ x ∈ Set.Icc v L,
      HasDerivWithinAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ))) (Set.Icc v L) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith : 0 < v) hx.1
    convert (Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := -(1 / 2 : ℝ))).hasDerivWithinAt using 1
    norm_num
  have hb : ∀ x ∈ Set.Ico v L,
      ‖(-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ))‖ ≤ A * L ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0 _)]
    norm_num
    have hp := power_bound hL (le_trans hv hx.1)
    have hn := Real.rpow_nonneg hx0 (-(3 / 2 : ℝ))
    linarith
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd hb L ⟨hvL, le_rfl⟩
  simpa only [Real.norm_eq_abs, abs_sub_comm] using hh

theorem decay_bound {X : ℝ} (hX : 1 < X) :
    X ^ (-(1 / 4 : ℝ)) ≤ B * Real.log X ^ (-(3 / 2 : ℝ)) := by
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX
  have hh := Real.log_le_rpow_div hX0.le (show (0 : ℝ) < 1 / 6 by norm_num)
  have hp := Real.rpow_le_rpow hL.le hh (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  have hp' : Real.log X ^ (3 / 2 : ℝ) ≤ B * X ^ (1 / 4 : ℝ) := by
    convert hp using 1
    rw [show X ^ (1 / 6 : ℝ) / (1 / 6 : ℝ) = 6 * X ^ (1 / 6 : ℝ) by ring,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX0.le _),
      ← Real.rpow_mul hX0.le]
    norm_num [B]
  have hh' := mul_le_mul_of_nonneg_right hp'
    (mul_nonneg (Real.rpow_nonneg hX0.le (-(1 / 4 : ℝ)))
      (Real.rpow_nonneg hL.le (-(3 / 2 : ℝ))))
  calc
    _ = Real.log X ^ (3 / 2 : ℝ) *
        (X ^ (-(1 / 4 : ℝ)) * Real.log X ^ (-(3 / 2 : ℝ))) := by
      rw [mul_left_comm, ← Real.rpow_add hL]
      norm_num
    _ ≤ (B * X ^ (1 / 4 : ℝ)) *
        (X ^ (-(1 / 4 : ℝ)) * Real.log X ^ (-(3 / 2 : ℝ))) := hh'
    _ = B * Real.log X ^ (-(3 / 2 : ℝ)) := by
      rw [mul_assoc, ← mul_assoc (X ^ (1 / 4 : ℝ)), ← Real.rpow_add hX0]
      norm_num

theorem BB_bounds {Y : ℝ} (hY : 0 ≤ Y) : 0 ≤ SqEvalPlan.BB Y ∧ SqEvalPlan.BB Y ≤ Y := by
  have hb (n : ℕ) : 0 ≤ Sq.b n ∧ Sq.b n ≤ 1 := by
    unfold Sq.b
    split_ifs <;> norm_num
  constructor
  · exact sum_nonneg (fun n _ => (hb n).1)
  · calc
      _ ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊, (1 : ℝ) := sum_le_sum (fun n _ => (hb n).2)
      _ = (⌊Y⌋₊ : ℝ) := by simp
      _ ≤ Y := Nat.floor_le hY


/-- Each atom denominator is positive, even for negative nu and small real w. -/
theorem atom_pos (ν : ℤ) (w : ℝ) (a : ℕ) {S : Finset ℕ}
    (hS : S ∈ (SqEvalPlan.Qset ν w).powerset) : 0 < SqEvalPlan.atomM a S := by
  have hs := mem_powerset.mp hS
  unfold SqEvalPlan.atomM
  apply Nat.mul_pos (by positivity)
  apply prod_pos
  intro p hp
  have hq := hs hp
  have hprime : p.Prime := by
    rcases mem_union.mp hq with h | h
    · exact Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
    · exact (mem_filter.mp h).2.1
  exact pow_pos hprime.pos _

theorem head_bound {C0 X m : ℝ}
    (hl : ∀ Y : ℝ, 2 ≤ Y →
      |SqEvalPlan.BB Y - SqEval.KL * Y * Real.log Y ^ (-(1 / 2 : ℝ))| ≤
        C0 * Y * Real.log Y ^ (-(3 / 2 : ℝ)))
    (hX : 4 ≤ X) (hm : 1 ≤ m) (hh : m ^ 2 ≤ X) :
    |SqEvalPlan.BB (X / m) - SqEval.KL * (X / m) * Real.log X ^ (-(1 / 2 : ℝ))| ≤
      (A * (|C0| + |SqEval.KL|)) * ((1 + Real.log m) / m) * X *
        Real.log X ^ (-(3 / 2 : ℝ)) := by
  have hX0 : 0 < X := by linarith
  have hm0 : 0 < m := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hY : 2 ≤ X / m := by
    apply (le_div_iff₀ hm0).2
    by_cases hm2 : m ≤ 2
    · nlinarith
    · nlinarith
  have hY0 : 0 < X / m := by positivity
  have hlog : Real.log (X / m) = Real.log X - Real.log m :=
    Real.log_div hX0.ne' hm0.ne'
  have hhalf : Real.log X / 2 ≤ Real.log (X / m) := by
    have ht := Real.log_le_log (sq_pos_of_pos hm0) hh
    rw [Real.log_pow] at ht
    norm_num at ht
    rw [hlog]
    linarith
  have hupper : Real.log (X / m) ≤ Real.log X := by rw [hlog]; linarith
  have hpow := power_bound hL hhalf
  have hshift := shift_bound hL hhalf hupper
  rw [hlog] at hshift
  have hshift' : |Real.log (X / m) ^ (-(1 / 2 : ℝ)) - Real.log X ^ (-(1 / 2 : ℝ))| ≤
      A * Real.log X ^ (-(3 / 2 : ℝ)) * Real.log m := by
    rw [hlog]
    convert hshift using 1
    ring
  have hland : |SqEvalPlan.BB (X / m) - SqEval.KL * (X / m) *
      Real.log (X / m) ^ (-(1 / 2 : ℝ))| ≤
      |C0| * (X / m) * (A * Real.log X ^ (-(3 / 2 : ℝ))) := by
    calc
      _ ≤ C0 * (X / m) * Real.log (X / m) ^ (-(3 / 2 : ℝ)) := hl _ hY
      _ ≤ |C0| * (X / m) * Real.log (X / m) ^ (-(3 / 2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C0) hY0.le)
          (Real.rpow_nonneg (Real.log_nonneg (by linarith : 1 ≤ X / m)) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hcoef : |C0| + |SqEval.KL| * Real.log m ≤
      (|C0| + |SqEval.KL|) * (1 + Real.log m) := by
    nlinarith only [mul_nonneg (abs_nonneg C0) hlogm, abs_nonneg SqEval.KL]
  calc
    _ = |(SqEvalPlan.BB (X / m) - SqEval.KL * (X / m) *
          Real.log (X / m) ^ (-(1 / 2 : ℝ))) +
        (SqEval.KL * (X / m) *
          (Real.log (X / m) ^ (-(1 / 2 : ℝ)) - Real.log X ^ (-(1 / 2 : ℝ))))| := by
      congr 1; ring
    _ ≤ |SqEvalPlan.BB (X / m) - SqEval.KL * (X / m) *
          Real.log (X / m) ^ (-(1 / 2 : ℝ))| +
        |SqEval.KL * (X / m) *
          (Real.log (X / m) ^ (-(1 / 2 : ℝ)) - Real.log X ^ (-(1 / 2 : ℝ)))| :=
      abs_add_le _ _
    _ ≤ |C0| * (X / m) * (A * Real.log X ^ (-(3 / 2 : ℝ))) +
        |SqEval.KL| * (X / m) *
          (A * Real.log X ^ (-(3 / 2 : ℝ)) * Real.log m) := by
      apply add_le_add hland
      rw [abs_mul, abs_mul, abs_of_pos hY0]
      exact mul_le_mul_of_nonneg_left hshift' (by positivity)
    _ = (|C0| + |SqEval.KL| * Real.log m) *
        (A * (X / m) * Real.log X ^ (-(3 / 2 : ℝ))) := by ring
    _ ≤ ((|C0| + |SqEval.KL|) * (1 + Real.log m)) *
        (A * (X / m) * Real.log X ^ (-(3 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_right hcoef (mul_nonneg
        (mul_nonneg A_nonneg hY0.le) (Real.rpow_nonneg hL.le _))
    _ = _ := by ring

/-- Tail comparison; no lower bound on X/m is used. -/
theorem tail_bound {X m : ℝ} (hX : 4 ≤ X) (hm : 1 ≤ m) (hh : X ≤ m ^ 2) :
    |SqEvalPlan.BB (X / m) - SqEval.KL * (X / m) * Real.log X ^ (-(1 / 2 : ℝ))| ≤
      ((1 + |SqEval.KL| * R) * B) * (1 / Real.sqrt m) * X *
        Real.log X ^ (-(3 / 2 : ℝ)) := by
  have hX0 : 0 < X := by linarith
  have hm0 : 0 < m := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hY0 : 0 ≤ X / m := by positivity
  have hr := R_nonneg
  have hR : Real.log X ^ (-(1 / 2 : ℝ)) ≤ R :=
    Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num : (1 : ℝ) < 4))
      (Real.log_le_log (by norm_num) hX) (by norm_num)
  have hinv : 1 / m ≤ X ^ (-(1 / 4 : ℝ)) / Real.sqrt m := by
    have hp := Real.rpow_le_rpow_of_nonpos hX0 hh (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
    have hpow : (m ^ 2) ^ (-(1 / 4 : ℝ)) = m ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
      norm_num
    rw [hpow] at hp
    calc
      _ = m ^ (-(1 / 2 : ℝ)) / Real.sqrt m := by
        rw [Real.rpow_neg hm0.le, ← Real.sqrt_eq_rpow]
        have hs := Real.sq_sqrt hm0.le
        have hs0 := Real.sqrt_pos.2 hm0
        field_simp
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_right hp (Real.sqrt_nonneg _)
  have hdecay := decay_bound (by linarith : 1 < X)
  have hmain : |SqEvalPlan.BB (X / m) - SqEval.KL * (X / m) *
      Real.log X ^ (-(1 / 2 : ℝ))| ≤ (1 + |SqEval.KL| * R) * (X / m) := by
    calc
      _ ≤ |SqEvalPlan.BB (X / m)| +
          |SqEval.KL * (X / m) * Real.log X ^ (-(1 / 2 : ℝ))| := abs_sub _ _
      _ ≤ X / m + |SqEval.KL| * (X / m) * Real.log X ^ (-(1 / 2 : ℝ)) := by
        rw [abs_of_nonneg (BB_bounds hY0).1, abs_mul, abs_mul,
          abs_of_nonneg hY0, abs_of_nonneg (Real.rpow_nonneg hL.le _)]
        exact add_le_add (BB_bounds hY0).2 le_rfl
      _ ≤ X / m + |SqEval.KL| * (X / m) * R := by
        gcongr
      _ = _ := by ring
  calc
    _ ≤ (1 + |SqEval.KL| * R) * (X / m) := hmain
    _ = (1 + |SqEval.KL| * R) * X * (1 / m) := by ring
    _ ≤ (1 + |SqEval.KL| * R) * X *
        (X ^ (-(1 / 4 : ℝ)) / Real.sqrt m) :=
      mul_le_mul_of_nonneg_left hinv (by have hr := R_nonneg; positivity)
    _ ≤ (1 + |SqEval.KL| * R) * X *
        ((B * Real.log X ^ (-(3 / 2 : ℝ))) / Real.sqrt m) := by
      gcongr
    _ = _ := by ring


/-- The uniform implication. The only hypotheses are the two frozen plan statements. -/
theorem evaluation_of (hc : SqEvalPlan.ConvSum) (hw : SqEvalPlan.Weights) :
    SqEvalPlan.Evaluation := by
  intro C0 hC ν hν
  let H : ℝ := A * (|C0| + |SqEval.KL|)
  let T : ℝ := (1 + |SqEval.KL| * R) * B
  let W1 : ℝ := 2 ^ (1 + (SqEvalPlan.oddP ν).card) * Real.exp 2
  let W2 : ℝ := 2 ^ (2 + (SqEvalPlan.oddP ν).card) * Real.exp 2
  have hH : 0 ≤ H := mul_nonneg A_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hT : 0 ≤ T := by have hr := R_nonneg; have hb := B_nonneg; dsimp [T]; positivity
  have hW1 : 0 ≤ W1 := by dsimp [W1]; positivity
  have hW2 : 0 ≤ W2 := by dsimp [W2]; positivity
  refine ⟨H * W2 + T * W1, add_nonneg (mul_nonneg hH hW2) (mul_nonneg hT hW1), ?_⟩
  intro w X hX
  have hX0 : 0 ≤ X := by linarith
  let E : ℝ := Real.log X ^ (-(3 / 2 : ℝ))
  have hE : 0 ≤ E := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  let Q := (SqEvalPlan.Qset ν w).powerset
  have hatom (a : ℕ) (S : Finset ℕ) (hS : S ∈ Q) :
      |SqEvalPlan.atomW ν a S * (SqEvalPlan.BB (X / (SqEvalPlan.atomM a S : ℝ)) -
        SqEval.KL * (X / (SqEvalPlan.atomM a S : ℝ)) * Real.log X ^ (-(1 / 2 : ℝ)))| ≤
      H * (|SqEvalPlan.atomW ν a S| * (1 + Real.log (SqEvalPlan.atomM a S : ℝ)) /
          (SqEvalPlan.atomM a S : ℝ)) * X * E +
      T * (|SqEvalPlan.atomW ν a S| / Real.sqrt (SqEvalPlan.atomM a S : ℝ)) * X * E := by
    have hmN := atom_pos ν w a hS
    have hm : (1 : ℝ) ≤ (SqEvalPlan.atomM a S : ℝ) := by exact_mod_cast hmN
    have hm0 : (0 : ℝ) < (SqEvalPlan.atomM a S : ℝ) := by exact_mod_cast hmN
    have hlogm := Real.log_nonneg hm
    have hhead0 : 0 ≤ H * (|SqEvalPlan.atomW ν a S| *
        (1 + Real.log (SqEvalPlan.atomM a S : ℝ)) / (SqEvalPlan.atomM a S : ℝ)) * X * E := by
      positivity
    have htail0 : 0 ≤ T * (|SqEvalPlan.atomW ν a S| /
        Real.sqrt (SqEvalPlan.atomM a S : ℝ)) * X * E := by positivity
    rw [abs_mul]
    by_cases hh : (SqEvalPlan.atomM a S : ℝ) ^ 2 ≤ X
    · have hb := mul_le_mul_of_nonneg_left (head_bound hC hX hm hh)
        (abs_nonneg (SqEvalPlan.atomW ν a S))
      have hb' : |SqEvalPlan.atomW ν a S| *
          |SqEvalPlan.BB (X / (SqEvalPlan.atomM a S : ℝ)) -
            SqEval.KL * (X / (SqEvalPlan.atomM a S : ℝ)) * Real.log X ^ (-(1 / 2 : ℝ))| ≤
          H * (|SqEvalPlan.atomW ν a S| * (1 + Real.log (SqEvalPlan.atomM a S : ℝ)) /
            (SqEvalPlan.atomM a S : ℝ)) * X * E := by
        convert hb using 1
        dsimp [H, E]
        ring
      exact le_trans hb' (le_add_of_nonneg_right htail0)
    · have hb := mul_le_mul_of_nonneg_left (tail_bound hX hm (le_of_not_ge hh))
        (abs_nonneg (SqEvalPlan.atomW ν a S))
      have hb' : |SqEvalPlan.atomW ν a S| *
          |SqEvalPlan.BB (X / (SqEvalPlan.atomM a S : ℝ)) -
            SqEval.KL * (X / (SqEvalPlan.atomM a S : ℝ)) * Real.log X ^ (-(1 / 2 : ℝ))| ≤
          T * (|SqEvalPlan.atomW ν a S| / Real.sqrt (SqEvalPlan.atomM a S : ℝ)) * X * E := by
        convert hb using 1
        dsimp [T, E]
        ring
      exact le_trans hb' (le_add_of_nonneg_left hhead0)
  have heq : SqEvalPlan.GG ν w X - SqEval.KL * SqEvalPlan.UU ν w * X *
        Real.log X ^ (-(1 / 2 : ℝ)) =
      ∑ a ∈ range 2, ∑ S ∈ Q, SqEvalPlan.atomW ν a S *
        (SqEvalPlan.BB (X / (SqEvalPlan.atomM a S : ℝ)) -
          SqEval.KL * (X / (SqEvalPlan.atomM a S : ℝ)) * Real.log X ^ (-(1 / 2 : ℝ))) := by
    rw [hc.1 ν hν w X, SqEvalPlan.UU]
    simp_rw [mul_sub, sum_sub_distrib, mul_sum, sum_mul]
    congr 1
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro S hS
    ring
  rw [heq]
  calc
    _ ≤ ∑ a ∈ range 2, ∑ S ∈ Q,
        |SqEvalPlan.atomW ν a S * (SqEvalPlan.BB (X / (SqEvalPlan.atomM a S : ℝ)) -
          SqEval.KL * (X / (SqEvalPlan.atomM a S : ℝ)) * Real.log X ^ (-(1 / 2 : ℝ)))| := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro a ha
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ range 2, ∑ S ∈ Q,
        (H * (|SqEvalPlan.atomW ν a S| * (1 + Real.log (SqEvalPlan.atomM a S : ℝ)) /
            (SqEvalPlan.atomM a S : ℝ)) * X * E +
          T * (|SqEvalPlan.atomW ν a S| / Real.sqrt (SqEvalPlan.atomM a S : ℝ)) * X * E) := by
      apply sum_le_sum
      intro a ha
      exact sum_le_sum (fun S hS => hatom a S hS)
    _ = H * (∑ a ∈ range 2, ∑ S ∈ Q,
          |SqEvalPlan.atomW ν a S| * (1 + Real.log (SqEvalPlan.atomM a S : ℝ)) /
            (SqEvalPlan.atomM a S : ℝ)) * X * E +
        T * (∑ a ∈ range 2, ∑ S ∈ Q,
          |SqEvalPlan.atomW ν a S| / Real.sqrt (SqEvalPlan.atomM a S : ℝ)) * X * E := by
      simp_rw [sum_add_distrib, mul_sum, sum_mul]
    _ ≤ H * W2 * X * E + T * W1 * X * E := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw ν w).2 hH) hX0) hE
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw ν w).1 hT) hX0) hE
    _ = (H * W2 + T * W1) * X * Real.log X ^ (-(3 / 2 : ℝ)) := by dsimp [E]; ring

end SqEvalEvaluation1459
