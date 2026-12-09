import SqTwistDefs
import WeightedDefs
import OwnerSqPins

/-!
# Consumer check for SqTwist

The audited Theorem thm:weighted (Cramér form, `Weighted.WCramBody`) at `F = f = b`, `C = 1`, `δ = 1/2`, `𝔞 = 1`,
with `Sq.DensityBody` and `Sq.BSumBody`, gives the first step of the proof of Corollary cor:squares (line 412):
`∑_{p ≤ x} log p · b(p + ν) = ∑_{n ≤ x} Λ_w(n) b(n + ν) + O(x L^{-3/4 + η})`.
-/

namespace OwnerSqCram

open Finset

/-- `b` with complex values. -/
noncomputable def bC (n : ℕ) : ℂ := ((Sq.b n : ℝ) : ℂ)

/-- The Cramér step for `b` (line 412). -/
def SqCramBody : Prop :=
  ∃ B0 : ℝ, ∀ (η : ℝ) (ν : ℤ), 0 < η → η < 1 / 2 → ν ≠ 0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ,
      Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt bC ((p : ℤ) + ν) -
          ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt bC ((n : ℤ) + ν)‖ ≤
        K * x * Real.log x ^ (-(3 / 4 : ℝ) + η)

theorem tau_one (n : ℕ) (hn : 1 ≤ n) : (TypeI.tau 1 n : ℝ) = 1 := by
  unfold TypeI.tau
  rw [pow_one, ArithmeticFunction.zeta_apply_ne (by omega)]
  norm_num

theorem multC : Weighted.MultC bC := by
  obtain ⟨h1, hm, _⟩ := OwnerSqPins.multPin
  refine ⟨by unfold bC; rw [h1]; norm_num, ?_⟩
  intro m n h
  unfold bC
  rw [hm m n h]
  push_cast
  ring

theorem norm_bC (n : ℕ) : ‖bC n‖ = Sq.b n := by
  unfold bC
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (OwnerSqPins.b_nonneg n)]

theorem sqCram (hW : Weighted.WCramBody) (hD : Sq.DensityBody) (hS : Sq.BSumBody) : SqCramBody := by
  obtain ⟨B0, hB⟩ := hW 1 le_rfl
  obtain ⟨E0, hE0, hDen⟩ := hD
  obtain ⟨Cs, hCs⟩ := hS
  refine ⟨B0, ?_⟩
  intro η ν hη hη2 hν
  obtain ⟨K, x0, hK⟩ := hB E0 η 1 ν hE0 hη hη2 le_rfl hν
  refine ⟨max K 0 * Real.exp Cs, max x0 3, ?_⟩
  intro x hx w hw1 hw2
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have key := hK x hx0 Sq.b (1 / 2) bC w OwnerSqPins.multPin
    (fun n hn => by rw [tau_one n hn]; exact OwnerSqPins.lePin n) (by norm_num) (by norm_num)
    (hDen x) multC (fun n _ => (norm_bC n).le) hw1 hw2
  simp only [Nat.cast_one, one_mul] at key
  refine le_trans key ?_
  have hsum := hCs x hx3
  have hexp : Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ)) ≤
      Real.log x ^ (1 / 2 : ℝ) * Real.exp Cs := by
    calc Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ))
        ≤ Real.exp (1 / 2 * Real.log (Real.log x) + Cs) := Real.exp_le_exp.2 hsum
      _ = Real.log x ^ (1 / 2 : ℝ) * Real.exp Cs := by
          rw [Real.exp_add, Real.rpow_def_of_pos hL]
          ring_nf
  have hpow : Real.log x ^ (-1 - (1 / 2 : ℝ) / 2 + η) * Real.log x ^ (1 / 2 : ℝ) =
      Real.log x ^ (-(3 / 4 : ℝ) + η) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hP : 0 ≤ x * Real.log x ^ (-1 - (1 / 2 : ℝ) / 2 + η) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hL.le _)
  calc K * x * Real.log x ^ (-1 - (1 / 2 : ℝ) / 2 + η) *
        Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ))
      = K * (x * Real.log x ^ (-1 - (1 / 2 : ℝ) / 2 + η) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ))) := by ring
    _ ≤ max K 0 * (x * Real.log x ^ (-1 - (1 / 2 : ℝ) / 2 + η) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hP (Real.exp_pos _).le)
    _ ≤ max K 0 * (x * Real.log x ^ (-1 - (1 / 2 : ℝ) / 2 + η) *
          (Real.log x ^ (1 / 2 : ℝ) * Real.exp Cs)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hP) (le_max_right _ _)
    _ = max K 0 * Real.exp Cs * x * Real.log x ^ (-(3 / 4 : ℝ) + η) := by
        rw [← hpow]; ring

end OwnerSqCram
