import SqTwistDefs

/-!
# `Sq.BSumBody` from `Sq.BandBody`

For `x ≥ 3` take `w = log 2` and `c = log x / log 2 ≥ 1`. Then `c * w = log x`, so `exp (c * w) = x` and
`exp w = 2`: the band of `Sq.bBand c w` is the set of primes `p` with `2 < p ≤ ⌊x⌋₊`, read with the same
`Icc 1 ⌊x⌋₊` as `Sq.BSumBody`. The primes of `Icc 1 ⌊x⌋₊` that are not `> 2` lie in `{2}`, and `b 2 / 2 ≤ 1/2`
since `b ≤ 1`. `BandBody` gives `bBand c w ≤ (1/2) log c + C / log 2`, and
`log c = log (log x) - log (log 2)`. So the constant is `1/2 - (1/2) log (log 2) + C / log 2`.
-/

namespace BSumFromBand1382

open Finset

theorem b_nonneg (n : ℕ) : 0 ≤ Sq.b n := by
  unfold Sq.b
  split_ifs <;> norm_num

theorem b_le_one (n : ℕ) : Sq.b n ≤ 1 := by
  unfold Sq.b
  split_ifs <;> norm_num

/-- The full prime sum up to `x` is at most `1/2` plus the sum over the primes `2 < p ≤ x`. -/
theorem sum_le_half_add_band (x : ℝ) :
    ∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ) ≤
      1 / 2 + ∑ q ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)),
        Sq.b q / (q : ℝ) := by
  have hfilt : ((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ => (2 : ℝ) < (p : ℝ)) =
      (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)) :=
    Finset.filter_filter _ _ _
  have hsplit : ∑ q ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)),
        Sq.b q / (q : ℝ) +
      ∑ q ∈ ((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ => ¬ (2 : ℝ) < (p : ℝ)),
        Sq.b q / (q : ℝ) =
      ∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b q / (q : ℝ) := by
    have h := Finset.sum_filter_add_sum_filter_not ((Icc 1 ⌊x⌋₊).filter Nat.Prime)
      (fun p : ℕ => (2 : ℝ) < (p : ℝ)) (fun q : ℕ => Sq.b q / (q : ℝ))
    rw [hfilt] at h
    exact h
  have hsub : ((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ => ¬ (2 : ℝ) < (p : ℝ)) ⊆
      ({2} : Finset ℕ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨_, hprime⟩, hle⟩ := hp
    have h2 : 2 ≤ p := hprime.two_le
    have hle' : (p : ℝ) ≤ 2 := not_lt.mp hle
    have hle'' : p ≤ 2 := by exact_mod_cast hle'
    rw [Finset.mem_singleton]
    omega
  have hrest : ∑ q ∈ ((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ => ¬ (2 : ℝ) < (p : ℝ)),
      Sq.b q / (q : ℝ) ≤ 1 / 2 := by
    calc _ ≤ ∑ q ∈ ({2} : Finset ℕ), Sq.b q / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun i _ _ => div_nonneg (b_nonneg i) (Nat.cast_nonneg i))
      _ = Sq.b 2 / 2 := by simp
      _ ≤ 1 / 2 := by
          have := b_le_one 2
          linarith
  linarith

/-- Target n7: `Sq.BSumBody` from `Sq.BandBody` (node n5). -/
theorem bSumBody_of_bandBody (hB : Sq.BandBody) : Sq.BSumBody := by
  obtain ⟨C, hC⟩ := hB
  refine ⟨1 / 2 - 1 / 2 * Real.log (Real.log 2) + C / Real.log 2, ?_⟩
  intro x hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hc : 1 ≤ Real.log x / Real.log 2 := by
    rw [le_div_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hband := hC (Real.log x / Real.log 2) (Real.log 2) hc le_rfl
  have hcw : Real.log x / Real.log 2 * Real.log 2 = Real.log x := by
    field_simp
  have hbandeq : Sq.bBand (Real.log x / Real.log 2) (Real.log 2) =
      ∑ q ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)), Sq.b q / (q : ℝ) := by
    unfold Sq.bBand
    rw [hcw, Real.exp_log hx0, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hlogdiv : Real.log (Real.log x / Real.log 2) =
      Real.log (Real.log x) - Real.log (Real.log 2) :=
    Real.log_div hlogx.ne' hlog2.ne'
  have habs := (abs_le.mp hband).2
  rw [hbandeq, hlogdiv] at habs
  have hsum := sum_le_half_add_band x
  linarith

end BSumFromBand1382
