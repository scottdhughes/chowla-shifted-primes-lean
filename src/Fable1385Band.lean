import SqTwistPlan

/-!
# Root of `Sq.BandBody` (node n5 of SqTwist)

From the plan statements `SqTwistPlan.OneModFour` (n36) and `SqTwistPlan.Transfer` (n37), and the
pin `Sq.PrimePin` (n12). For every real `x ≥ 2` (so `2 ≤ ⌊x⌋₊` and the prime `2` is in the sum),
`∑_{p ≤ x} b(p) log p / p = (log 2)/2 + ∑_{p ≤ x, p ≡ 1 (4)} log p / p`, because `b(2) = 1`,
`b(p) = 1` for `p ≡ 1 (4)`, `b(p) = 0` for `p ≡ 3 (4)`, and an odd prime is `1` or `3` modulo `4`.
So with `C` from `OneModFour`, the hypothesis of `Transfer` holds for the weight `a = Sq.b`, the
density `κ = 1/2` and `C0 = C + (log 2)/2`, for every real `x ≥ 2` (the edge `2 ≤ x < 3`, where the
sum over `p ≡ 1 (4)` is empty, included). `Transfer` then gives `Sq.BandBody` with the constant
`2 C0`; the band sum of `Transfer` at `a = Sq.b` is `Sq.bBand c w` by unfolding.
-/

open Finset

namespace Fable1385Band

/-- The weighted prime sum at weight `b`, for `x ≥ 2`, is `(log 2)/2` plus the sum over `p ≡ 1 (4)`. -/
theorem bPrimeSum_split (h12 : Sq.PrimePin) (x : ℝ) (hx : 2 ≤ x) :
    ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b p * Real.log p / (p : ℝ) =
      Real.log 2 / 2 +
        ∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1), Real.log p / (p : ℝ) := by
  obtain ⟨hb2, hb1, hb3⟩ := h12
  have h2mem : 2 ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    have h2le : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by norm_num, h2le⟩, Nat.prime_two⟩
  have hpt : ∀ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
      Sq.b p * Real.log p / (p : ℝ) =
        (if p = 2 then Real.log 2 / 2 else 0) + (if p % 4 = 1 then Real.log p / (p : ℝ) else 0) := by
    intro p hp
    have hpp : p.Prime := (mem_filter.mp hp).2
    rcases hpp.eq_two_or_odd with h | h
    · subst h
      rw [hb2, ite_eq_left rfl, ite_eq_right (by norm_num)]
      push_cast
      ring
    · have hne : p ≠ 2 := by
        intro h'
        rw [h'] at h
        norm_num at h
      have h13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h13 with h1 | h3
      · rw [hb1 p hpp h1, ite_eq_right hne, ite_eq_left h1]
        ring
      · rw [hb3 p hpp h3, ite_eq_right hne, ite_eq_right (by omega)]
        ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left h2mem,
    ← Finset.sum_filter, Finset.filter_filter]

/-- `Sq.BandBody` from `OneModFour` (n36), `Transfer` (n37) and `Sq.PrimePin` (n12). -/
theorem bandBody_of (h36 : SqTwistPlan.OneModFour) (h37 : SqTwistPlan.Transfer)
    (h12 : Sq.PrimePin) : Sq.BandBody := by
  obtain ⟨C, _hC0, hC⟩ := h36
  refine ⟨2 * (C + Real.log 2 / 2), ?_⟩
  intro c w hc hw
  have hF : ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Sq.b p * Real.log p / (p : ℝ) -
          1 / 2 * Real.log x| ≤ C + Real.log 2 / 2 := by
    intro x hx
    rw [bPrimeSum_split h12 x hx]
    have h := abs_le.mp (hC x hx)
    have hl2 : 0 ≤ Real.log 2 / 2 := by positivity
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  exact h37 Sq.b (1 / 2) (C + Real.log 2 / 2) hF c w hc hw

end Fable1385Band
