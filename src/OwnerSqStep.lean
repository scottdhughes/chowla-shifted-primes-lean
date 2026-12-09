import SqEvalDefs
import OwnerSqCram

/-!
# Audit proof of the hypothesis `SqEval.SqStep` of SqEval

`sqStep : OwnerSqCram.SqCramBody → SqModel.SqModelBody → SqEval.SqStep`: the Cramér step for `b` (Theorem
thm:weighted, `OwnerSqCram`) and Lemma lem:model for `b` (`SqModel.SqModelBody`, SqModel) give
(eq:squaresmodel), line 413, uniformly in `w`.
-/

namespace OwnerSqStep

open Finset

theorem sqStep (hC : OwnerSqCram.SqCramBody) (hM : SqModel.SqModelBody) : SqEval.SqStep := by
  obtain ⟨B0, hB0⟩ := hC
  intro η ν hη hη2 hν
  obtain ⟨K1, x1, h1⟩ := hB0 η ν hη hη2 hν
  obtain ⟨B1, K2, x2, h2⟩ := hM η ν hη hη2 hν
  refine ⟨max B0 B1, K1 + K2, max (max x1 x2) (Real.exp 1), ?_⟩
  intro x hx w hw hwup
  have hxm : max x1 x2 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_max_left _ _) hxm
  have hx2 : x2 ≤ x := le_trans (le_max_right _ _) hxm
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact hxe
  have hL0 : 0 < Real.log x := by linarith
  have hwB0 : Real.log x ^ B0 ≤ w :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)) hw
  have hwB1 : Real.log x ^ B1 ≤ w :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)) hw
  have e1 := h1 x hx1 w hwB0 hwup
  have e2 := h2 x hx2 w hwB1 hwup
  have hbC : OwnerSqCram.bC = SqModel.bC := rfl
  rw [hbC] at e1
  calc ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt SqModel.bC ((p : ℤ) + ν) -
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
            Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν)‖
      ≤ ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt SqModel.bC ((p : ℤ) + ν) -
          ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν)‖ +
        ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν) -
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
            Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν)‖ := by
          refine le_trans (le_of_eq ?_) (norm_add_le _ _)
          congr 1
          ring
    _ ≤ K1 * x * Real.log x ^ (-(3 / 4 : ℝ) + η) + K2 * x * Real.log x ^ (-(3 / 4 : ℝ) + η) :=
          add_le_add e1 e2
    _ = (K1 + K2) * x * Real.log x ^ (-(3 / 4 : ℝ) + η) := by ring

end OwnerSqStep
