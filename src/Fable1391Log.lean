import SqTwistPlan

/-!
# `SqTwistPlan.CharLogSum` (n23)

For a nonprincipal `χ` modulo `q ≥ 1`: the sum of `χ` over a full period `0, …, q - 1` is `0`
(`MulChar.sum_eq_zero_of_ne_one`), so every partial sum `G k = ∑_{j < k} χ j` has norm `≤ k % q ≤ q`.
Summation by parts (`Finset.sum_range_by_parts`) with weight `log i` and telescoping give
`‖∑_{m ≤ y} χ(m) log m‖ ≤ q log ⌊y⌋ + q log ⌊y⌋ ≤ 2 q log y`.
-/

namespace Fable1391Log

open Finset

lemma sum_range_period_eq_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q) (hχ : χ ≠ 1) :
    ∑ j ∈ range q, χ (j : ZMod q) = 0 := by
  have : NeZero q := ⟨by omega⟩
  have h0 : ∑ a : ZMod q, χ a = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  rw [← h0]
  refine Finset.sum_bij' (fun (j : ℕ) _ => ((j : ℕ) : ZMod q)) (fun (a : ZMod q) _ => a.val) ?_ ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_univ _
  · intro a _
    exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro j hj
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro j _
    rfl

lemma sum_range_mul_eq_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q) (hχ : χ ≠ 1)
    (k : ℕ) : ∑ j ∈ range (q * k), χ (j : ZMod q) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih, zero_add]
    calc ∑ x ∈ range q, χ (((q * k + x : ℕ) : ZMod q))
        = ∑ x ∈ range q, χ (x : ZMod q) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      _ = 0 := sum_range_period_eq_zero χ hq hχ

lemma norm_partial_le {q : ℕ} (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q) (hχ : χ ≠ 1) (k : ℕ) :
    ‖∑ j ∈ range k, χ (j : ZMod q)‖ ≤ q := by
  have hk : k = q * (k / q) + k % q := (Nat.div_add_mod k q).symm
  rw [hk, Finset.sum_range_add, sum_range_mul_eq_zero χ hq hχ, zero_add]
  have hmod : k % q < q := Nat.mod_lt k (by omega)
  calc ‖∑ x ∈ range (k % q), χ (((q * (k / q) + x : ℕ) : ZMod q))‖
      ≤ ∑ x ∈ range (k % q), ‖χ (((q * (k / q) + x : ℕ) : ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ range (k % q), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        exact DirichletCharacter.norm_le_one χ _
    _ = ((k % q : ℕ) : ℝ) := by simp
    _ ≤ q := by exact_mod_cast hmod.le

theorem charLogSum : SqTwistPlan.CharLogSum := by
  intro q χ hq hχ y hy
  set N := ⌊y⌋₊ with hN
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff y).mpr hy
  have hNy : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  -- the sum over `Icc 1 N` as a sum over `range (N + 1)` with a real weight
  have hconv : ∑ m ∈ Icc 1 N, χ (m : ZMod q) * ((Real.log m : ℝ) : ℂ) =
      ∑ i ∈ range (N + 1), (Real.log (i : ℝ)) • χ (i : ZMod q) := by
    have h1 : ∑ m ∈ Icc 1 N, χ (m : ZMod q) * ((Real.log m : ℝ) : ℂ) =
        ∑ m ∈ Icc 1 N, (Real.log (m : ℝ)) • χ (m : ZMod q) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Complex.real_smul, mul_comm]
    rw [h1]
    apply Finset.sum_subset
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_range]
      omega
    · intro m hm hm'
      simp only [Finset.mem_Icc, Finset.mem_range, not_and, not_le] at hm hm'
      have hm0 : m = 0 := by omega
      subst hm0
      simp
  rw [hconv, Finset.sum_range_by_parts, Nat.add_sub_cancel]
  -- the increments of `log` are nonnegative
  have hinc : ∀ i : ℕ, 0 ≤ Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ) := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      simp
    · have hi : (0 : ℝ) < i := by exact_mod_cast h
      have : Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
        Real.log_le_log hi (by push_cast; linarith)
      linarith
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hG := norm_partial_le χ hq hχ
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hfirst : ‖Real.log (N : ℝ) • ∑ i ∈ range (N + 1), χ (i : ZMod q)‖ ≤ q * Real.log N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlogN, mul_comm]
    exact mul_le_mul_of_nonneg_right (hG _) hlogN
  have hsecond : ‖∑ i ∈ range N, (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) •
      ∑ j ∈ range (i + 1), χ (j : ZMod q)‖ ≤ q * Real.log N := by
    calc ‖∑ i ∈ range N, (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) •
          ∑ j ∈ range (i + 1), χ (j : ZMod q)‖
        ≤ ∑ i ∈ range N, ‖(Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) •
          ∑ j ∈ range (i + 1), χ (j : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range N, q * (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hinc i), mul_comm]
          exact mul_le_mul_of_nonneg_right (hG _) (hinc i)
      _ = q * ∑ i ∈ range N, (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) := by
          rw [Finset.mul_sum]
      _ = q * Real.log N := by
          rw [Finset.sum_range_sub (fun i : ℕ => Real.log (i : ℝ)) N]
          simp
  have hlogle : Real.log (N : ℝ) ≤ Real.log y := Real.log_le_log hNpos hNy
  calc ‖Real.log (N : ℝ) • ∑ i ∈ range (N + 1), χ (i : ZMod q) -
        ∑ i ∈ range N, (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) •
          ∑ j ∈ range (i + 1), χ (j : ZMod q)‖
      ≤ ‖Real.log (N : ℝ) • ∑ i ∈ range (N + 1), χ (i : ZMod q)‖ +
        ‖∑ i ∈ range N, (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) •
          ∑ j ∈ range (i + 1), χ (j : ZMod q)‖ := norm_sub_le _ _
    _ ≤ q * Real.log N + q * Real.log N := add_le_add hfirst hsecond
    _ = 2 * (q : ℝ) * Real.log N := by ring
    _ ≤ 2 * (q : ℝ) * Real.log y := by
        apply mul_le_mul_of_nonneg_left hlogle
        positivity

end Fable1391Log
