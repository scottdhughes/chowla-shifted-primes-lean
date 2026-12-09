import TwoPlan

/-!
Proof of the frozen `TwoPlan.PairFromChow` (Two).
`η < 1`: `Mob.ChowBody` at `f = g = h` (the prime hypothesis holds at every prime, so at every large one).
`η ≥ 1`: the trivial bound. Each summand has norm at most `1` (`Mob.MultD` gives `‖h n‖ ≤ 1`, and `Mob.atInt`
is `h` or `0`), so the norm of the sum is at most `⌊x⌋₊ ≤ x`; for `x ≥ 3`, `log x ≥ 1` and the exponent
`-1 + η ≥ 0`, so `1 ≤ (log x) ^ (-1 + η)`. Take `C = 1`, `x0 = 3`.
-/

namespace TwoPlanPfPairF1056

open Finset

theorem atInt_norm_le (h : ℕ → ℂ) (hb : ∀ n : ℕ, ‖h n‖ ≤ 1) (m : ℤ) : ‖Mob.atInt h m‖ ≤ 1 := by
  unfold Mob.atInt
  split_ifs
  · exact hb _
  · simp

theorem sum_norm_le (h : ℕ → ℂ) (hb : ∀ n : ℕ, ‖h n‖ ≤ 1) (a1 a2 : ℕ) (b1 b2 : ℤ) (x : ℝ) (hx : 0 ≤ x) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt h ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt h ((a2 : ℤ) * (n : ℤ) + b2)‖ ≤ x := by
  calc ‖∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt h ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt h ((a2 : ℤ) * (n : ℤ) + b2)‖
      ≤ ∑ n ∈ Icc 1 ⌊x⌋₊,
          ‖Mob.atInt h ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt h ((a2 : ℤ) * (n : ℤ) + b2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) := by
        apply sum_le_sum
        intro n _
        rw [norm_mul]
        have h1 := atInt_norm_le h hb ((a1 : ℤ) * (n : ℤ) + b1)
        have h2 := atInt_norm_le h hb ((a2 : ℤ) * (n : ℤ) + b2)
        have h1' : 0 ≤ ‖Mob.atInt h ((a1 : ℤ) * (n : ℤ) + b1)‖ := norm_nonneg _
        have h2' : 0 ≤ ‖Mob.atInt h ((a2 : ℤ) * (n : ℤ) + b2)‖ := norm_nonneg _
        nlinarith
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

theorem pairFromChow : TwoPlan.PairFromChow := by
  intro hChow h hM hp η a1 a2 b1 b2 hη ha1 ha2 hne
  by_cases hη1 : η < 1
  · obtain ⟨C, x0, H⟩ := hChow η a1 a2 b1 b2 hη hη1 ha1 ha2 hne
    exact ⟨C, x0, fun x hx => H x hx h h hM hM (fun p hpr _ => ⟨hp p hpr, hp p hpr⟩)⟩
  · refine ⟨1, 3, fun x hx => ?_⟩
    have hx0 : 0 ≤ x := by linarith
    have hlog : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_three
      linarith
    have hr : 1 ≤ Real.log x ^ (-(1 : ℝ) + η) := Real.one_le_rpow hlog (by linarith)
    calc _ ≤ x := sum_norm_le h hM.2.2 a1 a2 b1 b2 x hx0
      _ = 1 * x * 1 := by ring
      _ ≤ 1 * x * Real.log x ^ (-(1 : ℝ) + η) := by
        apply mul_le_mul_of_nonneg_left hr
        linarith

end TwoPlanPfPairF1056
