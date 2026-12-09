import N20Main
import FirstProof
import CorePinsProof
import VsumPinsProof
import FactorialProof
import Legendre380
import Correction380
import CorrectionBoundProof
import TruncPlan

/-!
# RecipAbs1218: `TruncPlan.RecipAbs` (n54; Trunc). A leaf.

Fresh namespace `Opus1218S2`. Uses the mertens pack (sources_prior/mertens) unchanged: Mertens' first theorem
`MertensV3.First` (`first_of`, as in sources_prior/README.md) and the band estimate
`(MertensV3.Transfer.partialSummation corePins vsumPins).2.2 First`: there is `C ≥ 0` with
`|Band.Vsum c w − log c| ≤ C / w` for `c ≥ 1`, `w ≥ log 2`.

At `w = log 2`, `c = log y / log 2` (`c ≥ 1` iff `y ≥ 2`): `e^w = 2` and `e^{cw} = y`, so `Band.Vsum c w` is the
sum of `1/p` over the primes `2 < p ≤ ⌊y⌋`, and the primes `≤ ⌊y⌋` are these and `2`. With
`log c = log log y − log log 2`: `|∑_{p ≤ y} 1/p − log log y| ≤ 1/2 + C/log 2 + |log log 2|` for every `y ≥ 2`.
-/

namespace Opus1218S2

open Finset

theorem first : MertensV3.First :=
  MertensV3.first_of (MertensV3.factorialBounds_of MertensV3.corePins)
    (MertensV3.legendreComparison_of (MertensV3.correctionPins_of MertensV3.corePins))
    (MertensV3.correctionBound_of (MertensV3.correctionPins_of MertensV3.corePins))

theorem band : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w →
    |Band.Vsum c w - Real.log c| ≤ C / w :=
  (MertensV3.Transfer.partialSummation MertensV3.corePins Band.vsumPins).2.2 first

/-- For `y ≥ 2` the primes `≤ y` are `2` and the band `(e^{log 2}, e^{(log y / log 2) log 2}] = (2, y]`. -/
theorem prime_sum_split (y : ℝ) (hy : 2 ≤ y) :
    ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      1 / 2 + Band.Vsum (Real.log y / Real.log 2) (Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy0 : 0 < y := by linarith
  have hcw : Real.log y / Real.log 2 * Real.log 2 = Real.log y := div_mul_cancel₀ _ hl2.ne'
  have h2y : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  unfold Band.Vsum
  rw [hcw, Real.exp_log hy0, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hset : (Icc 1 ⌊y⌋₊).filter Nat.Prime =
      insert 2 ((Finset.range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ))) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩
      by_cases h : p = 2
      · exact Or.inl h
      · right
        refine ⟨by omega, hp, ?_⟩
        have : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h)
        exact_mod_cast this
    · rintro (h | ⟨h1, hp, _⟩)
      · subst h
        exact ⟨⟨by norm_num, h2y⟩, Nat.prime_two⟩
      · exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  have hnot : (2 : ℕ) ∉
      (Finset.range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)) := by
    simp
  rw [hset, Finset.sum_insert hnot]
  norm_num

theorem recipAbs : TruncPlan.RecipAbs := by
  obtain ⟨C, _, hC⟩ := band
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / 2 + C / Real.log 2 + |Real.log (Real.log 2)|, ?_⟩
  intro y hy
  have hy1 : 1 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy1
  have hc : 1 ≤ Real.log y / Real.log 2 := by
    rw [le_div_iff₀ hl2, one_mul]
    exact Real.log_le_log (by norm_num) hy
  have hb := hC (Real.log y / Real.log 2) hc (Real.log 2) le_rfl
  rw [Real.log_div hly.ne' hl2.ne'] at hb
  rw [prime_sum_split y hy]
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have hb3 := neg_abs_le (Real.log (Real.log 2))
  have hb4 := le_abs_self (Real.log (Real.log 2))
  rw [abs_le]
  constructor <;> linarith

end Opus1218S2
