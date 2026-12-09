import TwoPlan

/-!
# SignMuExpand (node n54): the exact expansion of step 3

For `1 ≤ n ≤ N` with `n + ν ≥ 1`, write `a = μ(n)`, `b = μ(n + ν)`. Each of `a`, `b` is `0` (not squarefree)
or `±1` (squarefree), and for `e1, e2 ∈ {1, -1}`:
`4 · 1[a = e1 ∧ b = e2] = 1[n, n + ν squarefree] + e1 a b² + e2 a² b + e1 e2 a b`
(if both are squarefree the right side is `(1 + e1 a)(1 + e2 b)`; if not, both sides are `0`).
Summing over `F = {1 ≤ n ≤ N : n + ν ≥ 1}` gives the frozen identity. Both counted sets of the statement
carry the condition `0 < n + ν` themselves, so they are filters of `F`.
-/

open Finset

namespace TwoSignMuExpand

/-- `μ(n)` is `0` off the squarefree numbers and `±1` on them. -/
theorem mu_vals (n : ℕ) : (ArithmeticFunction.moebius n = 0 ∧ ¬ Squarefree n) ∨
    ((ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1) ∧ Squarefree n) := by
  by_cases h : Squarefree n
  · right
    refine ⟨?_, h⟩
    have := ArithmeticFunction.abs_moebius_eq_one_of_squarefree h
    rcases abs_eq (zero_le_one) |>.mp this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  · left
    exact ⟨ArithmeticFunction.moebius_eq_zero_of_not_squarefree h, h⟩

/-- The pointwise identity, over every case of `a`, `b`, `e1`, `e2`. -/
theorem pointwise (a b e1 e2 : ℤ) (sa sb : Prop) [Decidable sa] [Decidable sb]
    (ha : (a = 0 ∧ ¬ sa) ∨ ((a = 1 ∨ a = -1) ∧ sa)) (hb : (b = 0 ∧ ¬ sb) ∨ ((b = 1 ∨ b = -1) ∧ sb))
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) :
    4 * (if a = e1 ∧ b = e2 then (1:ℤ) else 0) =
      (if sa ∧ sb then 1 else 0) + e1 * (a * b ^ 2) + e2 * (a ^ 2 * b) + e1 * e2 * (a * b) := by
  rcases ha with ⟨rfl, hsa⟩ | ⟨ha | ha, hsa⟩ <;> rcases hb with ⟨rfl, hsb⟩ | ⟨hb | hb, hsb⟩ <;>
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> (try subst ha) <;> (try subst hb) <;>
    simp [hsa, hsb]

/-- SignMuExpand, exactly as frozen in `TwoPlan` (sha256 d8e88adb…). -/
theorem signMuExpand : TwoPlan.SignMuExpand := by
  intro ν e1 e2 N he1 he2
  set F := (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν) with hF
  have h1 : (Icc 1 N).filter (fun n : ℕ => ArithmeticFunction.moebius n = e1 ∧ 0 < (n : ℤ) + ν ∧
      ArithmeticFunction.moebius ((n : ℤ) + ν).toNat = e2) =
      F.filter (fun n : ℕ => ArithmeticFunction.moebius n = e1 ∧
        ArithmeticFunction.moebius ((n : ℤ) + ν).toNat = e2) := by
    ext n; simp only [hF, mem_filter]; tauto
  have h2 : (Icc 1 N).filter (fun n : ℕ => Squarefree n ∧ 0 < (n : ℤ) + ν ∧
      Squarefree ((n : ℤ) + ν).toNat) =
      F.filter (fun n : ℕ => Squarefree n ∧ Squarefree ((n : ℤ) + ν).toNat) := by
    ext n; simp only [hF, mem_filter]; tauto
  rw [h1, h2, card_filter, card_filter]
  push_cast
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  have := pointwise (ArithmeticFunction.moebius n) (ArithmeticFunction.moebius ((n : ℤ) + ν).toNat) e1 e2
    (Squarefree n) (Squarefree ((n : ℤ) + ν).toNat) (mu_vals n) (mu_vals _) he1 he2
  linear_combination this

end TwoSignMuExpand
