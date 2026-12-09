import TruncPlan

/-!
# CZExp1218: `TruncPlan.CZExp` (n57; Trunc). A leaf; Mathlib only.

Fresh namespace `Opus1218S2`. For a prime `p` (so `p ≥ 2`): `p/(p−1) = 1 + 1/(p−1) ≤ exp(1/(p−1))`, hence
`cZ w ≤ exp(∑_{p ≤ w} 1/(p−1))`, and `∑_{p ≤ w} 1/(p−1) = ∑_{p ≤ w} 1/p + ∑_{p ≤ w} (1/(p−1) − 1/p)` with
`∑_{p ≤ w} (1/(p−1) − 1/p) ≤ ∑_{2 ≤ m ≤ ⌊w⌋} (1/(m−1) − 1/m) ≤ 1` (nonnegative terms; telescoping,
`= 1 − 1/⌊w⌋` when `⌊w⌋ ≥ 1`). Every real `w`; for `w < 2` the product is empty and `1 ≤ exp 1`.
-/

namespace Opus1218S2

open Finset

/-- Telescoping: `∑_{m ∈ [2, N+1]} (1/(m−1) − 1/m) = 1 − 1/(N+1)`. -/
theorem tele (N : ℕ) :
    ∑ m ∈ Icc 2 (N + 1), ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    rw [show ((N : ℝ) + 1 + 1 - 1) = (N : ℝ) + 1 by ring]
    ring

theorem tele_le (N : ℕ) : ∑ m ∈ Icc 2 N, ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ)) ≤ 1 := by
  rcases N with _ | N
  · simp
  · rw [tele N]
    have : 0 < 1 / ((N : ℝ) + 1) := by positivity
    linarith

theorem czExp : TruncPlan.CZExp := by
  intro w
  unfold Rough.cZ
  set P := (Icc 1 ⌊w⌋₊).filter Nat.Prime with hP
  have hp2 : ∀ p ∈ P, (2 : ℝ) ≤ p := by
    intro p hp
    have := (Finset.mem_filter.mp hp).2.two_le
    exact_mod_cast this
  have hfac : ∀ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (1 / ((p : ℝ) - 1)) := by
    intro p hp
    have h2 := hp2 p hp
    have hpos : (p : ℝ) - 1 ≠ 0 := by linarith
    have hid : (p : ℝ) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) + 1 := by
      field_simp
      ring
    rw [hid]
    exact Real.add_one_le_exp _
  have hprod : ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) ≤ ∏ p ∈ P, Real.exp (1 / ((p : ℝ) - 1)) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have h2 := hp2 p hp
      exact div_nonneg (by linarith) (by linarith)
    · exact hfac
  rw [← Real.exp_sum] at hprod
  have hsplit : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) =
      ∑ p ∈ P, (1 : ℝ) / (p : ℝ) + ∑ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hsub : P ⊆ Icc 2 ⌊w⌋₊ := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.2.two_le, hp.1.2⟩
  have hnonneg : ∀ m ∈ Icc 2 ⌊w⌋₊, m ∉ P →
      (0 : ℝ) ≤ (1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
    intro m hm _
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have h1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le h1 (by linarith)
  have hdiff : ∑ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg).trans (tele_le _)
  calc ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (∑ p ∈ P, 1 / ((p : ℝ) - 1)) := hprod
    _ ≤ Real.exp (1 + ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [hsplit]
      linarith

end Opus1218S2
