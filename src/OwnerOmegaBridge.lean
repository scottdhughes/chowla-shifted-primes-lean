import OwnerSqModelPins
import OmegaSDDefs

/-! Audit bridge (outside OmegaSD): the chain's `v_w` at `ν = 2` is `Π(w) h_w` for `w ≥ 2`. -/

namespace OwnerOmegaBridge

open Finset

private theorem odd_iff {p : ℕ} (hp : p.Prime) : ¬ p ∣ 2 * (2 : ℤ).natAbs ↔ 2 < p := by
  have h4 : 2 * (2 : ℤ).natAbs = 2 ^ 2 := by norm_num
  rw [h4]
  constructor
  · intro h
    by_contra hlt
    have : p = 2 := le_antisymm (by omega) hp.two_le
    subst this
    exact h (dvd_pow_self 2 (by norm_num))
  · intro h hd
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    omega

theorem hw_eq (w : ℝ) (N : ℕ) :
    ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * (2 : ℤ).natAbs),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) = OmegaSD.hw w N := by
  unfold OmegaSD.hw
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [odd_iff (Nat.prime_of_mem_primeFactors hp)]
  tauto

theorem piW_eq (w : ℝ) (hw : 2 ≤ w) : SqModel.vw 2 w 1 = OmegaSD.PiW w := by
  have hfl : 2 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have hset : (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (2 : ℤ).natAbs ∧ ¬ p ∣ 1) =
      (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ 2 < p) := by
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨hp, h4, -⟩
      exact ⟨hp, (odd_iff hp).mp h4⟩
    · rintro ⟨hp, h2⟩
      exact ⟨hp, (odd_iff hp).mpr h2, fun h1 => hp.one_lt.ne' (Nat.dvd_one.mp h1)⟩
  have hsplit : (Icc 1 ⌊w⌋₊).filter Nat.Prime =
      insert 2 ((Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_insert]
    constructor
    · rintro ⟨hI, hp⟩
      rcases eq_or_lt_of_le hp.two_le with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨hI, hp, h⟩
    · rintro (rfl | ⟨hI, hp, -⟩)
      · exact ⟨⟨by norm_num, hfl⟩, Nat.prime_two⟩
      · exact ⟨hI, hp⟩
  have hnot : (2 : ℕ) ∉ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ 2 < p) := by simp
  unfold SqModel.vw Rough.cZ OmegaSD.PiW
  rw [hset, hsplit, Finset.prod_insert hnot, mul_assoc, ← Finset.prod_mul_distrib]
  have h2 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rw [h2]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The chain's `v_w(N)` at `ν = 2` is `Π(w) h_w(N)`, for every real `w ≥ 2` and `N ≥ 1`. -/
theorem vw_eq (w : ℝ) (hw : 2 ≤ w) (N : ℕ) (hN : 1 ≤ N) :
    SqModel.vw 2 w N = OmegaSD.PiW w * OmegaSD.hw w N := by
  rw [OwnerSqModelPins.vwFactor 2 w N hN, piW_eq w hw, hw_eq]

end OwnerOmegaBridge
