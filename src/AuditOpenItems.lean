import JointThmCof
import SharpLogMain
import OwnerBVBridge
import OwnerModuliHyps
import AuditFundLemma
import AuditCramerFinal

/-!
# Composition of joint single-`K0` cofactor theorems and sharp `x (log L) / L` lower bound

1. **Theorems 12 and 36 (`thm:cofactor` and `thm:low`) with a single `K0`:**
 - `thm_cofactor_joint : JointThmCof.JointStdBody`
 - `thm_low_joint : JointThmCof.JointLowBody`
 Each has ONE `B` (depending on `A` only), ONE `K0 ≥ 1`, and ONE `Cflat0` (for `thm:low`)
 shared across both displays simultaneously, from ONLY the four engine literature inputs
 (`ArcsZS.FordZeta`, `ArcsMS.KhaleZF`, `ArcsMS.FordHurwitz`, `ArcsMS.SWIK`) and no Shiu bound.

2. **Proposition 4 (`prop:sharp`), new second sentence (`x (log L) / L` lower bound):**
 - `prop_sharp_log : SharpLogMain.Body2Log` — ZERO literature hypotheses! Holds for EVERY
 nonzero integer `ν ≠ 0` (even or odd) and EVERY `2 |ν| ≤ w ≤ exp((log x)^{1/2})`.
 - `prop_sharp_log_B0` — for EVERY `B0 > 0`, every `ν ≠ 0`, and every `L^{B0} ≤ w ≤ exp(L^{1/2})`,
 in the exact expression of Theorem 3 (`OwnerSharpBridge.cramExpr`), ZERO hypotheses.
 - `cram_sharp_log` — for EVERY real `B0` and EVERY `ν ≠ 0`, Theorem 3 cannot hold uniformly
 with `o(x (log L) / L)`, ZERO hypotheses.
 - `cramer_and_sharp_range` — combined with `AuditCramerFinal.cramerBody` (from the four
 engine inputs): there is `B0 ≥ 1` such that BOTH Theorem 3 holds on `[L^{B0}, exp(L^{1/2})]`
 AND Proposition 4's `x (log L) / L` lower bound holds for every `ν ≠ 0` and every `w` in that
 same range.
-/

namespace AuditOpenItems

open Finset

/-! ## Item 1: Single-`K0` Theorems 12 and 36 -/

theorem thm_low_joint (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF)
    (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) : JointThmCof.JointLowBody :=
  JointThmCof.low hF hk hf hs

theorem thm_cofactor_joint (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF)
    (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) : JointThmCof.JointStdBody :=
  JointThmCof.std hF hk hf hs

theorem thm_low_joint_implies_old : JointThmCof.JointLowBody → ThmCof.Low1Body ∧ ThmCof.Low2Body :=
  JointThmCof.low_implies_old

theorem thm_cofactor_joint_implies_old :
    JointThmCof.JointStdBody → ThmCof.Std1Body ∧ ThmCof.Std2Body :=
  JointThmCof.std_implies_old

/-! ## Item 2: Proposition 4, new second sentence (`x (log L) / L` lower bound, zero hypotheses) -/

/-- Unconditional (zero literature inputs) proof of Proposition 4, second sentence. -/
theorem prop_sharp_log : SharpLogMain.Body2Log :=
  SharpLogMain.main2Log OwnerBVBridge.bvIn AuditFundLemma.lower
    OwnerModuliHyps.dyadicIn OwnerModuliHyps.bandEst

/-- The new second sentence of Proposition 4 written out completely explicitly (own text, no
`SharpLogMain.` or `Sharp.` abbreviations), for every `ν ≠ 0` and every `2 |ν| ≤ w ≤ exp(L^{1/2})`. -/
theorem prop_sharp_log_explicit :
    ∀ ν : ℤ, ν ≠ 0 → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ,
      (2 * ν.natAbs : ℝ) ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) → ∃ f : ℕ → ℂ,
        (f 1 = 1 ∧ (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) ∧ ∀ n : ℕ, f n = 1 ∨ f n = -1) ∧
          c * x * Real.log (Real.log x) / Real.log x ≤
            ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) *
                  (if 0 < (p : ℤ) + ν then f ((p : ℤ) + ν).toNat else 0) -
                ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Moduli.Lw w n : ℝ) : ℂ) *
                  (if 0 < (n : ℤ) + ν then f ((n : ℤ) + ν).toNat else 0)‖ := prop_sharp_log

/-- Unconditional proof in the exact expression of Theorem 3 (`Cramer.CramerBody`) for every `B0 > 0`
and every `ν ≠ 0`. -/
theorem prop_sharp_log_B0 (B0 : ℝ) (hB0 : 0 < B0) :
    ∀ ν : ℤ, ν ≠ 0 → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ w : ℝ, Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ∃ f : ℕ → ℂ, Mob.MultD f ∧ (∀ n : ℕ, f n = 1 ∨ f n = -1) ∧
          c * x * Real.log (Real.log x) / Real.log x ≤ ‖OwnerSharpBridge.cramExpr f w ν x‖ :=
  SharpLogMain.body2Log_chain prop_sharp_log B0 hB0

/-- Unconditional sharpness: Theorem 3 admits no uniform `o(x (log L) / L)` error bound for any `B0`
and any `ν ≠ 0`. -/
theorem cram_sharp_log (B0 : ℝ) (ν : ℤ) (hν : ν ≠ 0) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (f : ℕ → ℂ) (w : ℝ), Mob.MultD f →
        Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖OwnerSharpBridge.cramExpr f w ν x‖ ≤ ε * x * Real.log (Real.log x) / Real.log x :=
  SharpLogMain.cram_sharp_log prop_sharp_log B0 ν hν

/-- Theorem 3 and Proposition 4's second sentence with ONE shared `B0 ≥ 1` (from the four engine
inputs of Theorem 3). -/
theorem cramer_and_sharp_range (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF)
    (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    ∃ B0 : ℝ, 1 ≤ B0 ∧
      (∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ fa : ℕ, 1 ≤ fa → ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ f : ℕ → ℂ, Mob.MultD f →
          ∀ w : ℝ, Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
            ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
                  ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f (((fa : ℤ) * (p : ℤ)) + ν) -
                ∑ n ∈ Icc 1 ⌊x⌋₊,
                  ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f (((fa : ℤ) * (n : ℤ)) + ν)‖ ≤
              C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)) ∧
      (∀ ν : ℤ, ν ≠ 0 → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x →
        ∀ w : ℝ, Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
          ∃ f : ℕ → ℂ, Mob.MultD f ∧ (∀ n : ℕ, f n = 1 ∨ f n = -1) ∧
            c * x * Real.log (Real.log x) / Real.log x ≤ ‖OwnerSharpBridge.cramExpr f w ν x‖) := by
  obtain ⟨B0raw, hCram⟩ := AuditCramerFinal.cramerBody hF hk hf hs
  let B0 : ℝ := max 1 B0raw
  refine ⟨B0, le_max_left 1 B0raw, ?_, prop_sharp_log_B0 B0 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))⟩
  intro η hη0 hη1 fa hfa ν hν
  obtain ⟨C, x0, hbd⟩ := hCram η fa ν hη0 hη1 hfa hν
  refine ⟨C, max x0 (Real.exp 1), ?_⟩
  intro x hx f hf w hw1 hw2
  have hxe : Real.exp 1 ≤ x := (le_max_right x0 _).trans hx
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe; rwa [Real.log_exp] at this
  have hw0 : Real.log x ^ B0raw ≤ w :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right 1 B0raw)).trans hw1
  exact hbd x ((le_max_left x0 _).trans hx) f w hf hw0 hw2

end AuditOpenItems
