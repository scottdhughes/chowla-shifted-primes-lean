import SqModelDefs

/-!
# Audit proofs of the three pins of SqModel

`vwVals : SqModel.VwVals`, `vwBounds : SqModel.VwBounds`, `vwFactor : SqModel.VwFactor`. Imports the frozen
`SqModelDefs` only. Also `cZ3`, `cZ5` (two values of `Rough.cZ`) and `cZ_nonneg`.
-/

namespace OwnerSqModelPins

open Finset

theorem primes3 : (Icc 1 3).filter Nat.Prime = {2, 3} := by decide
theorem primes5 : (Icc 1 5).filter Nat.Prime = {2, 3, 5} := by decide

theorem cZ3 : Rough.cZ 3 = 3 := by
  unfold Rough.cZ
  rw [show ⌊(3 : ℝ)⌋₊ = 3 from Nat.floor_ofNat 3, primes3]
  norm_num

theorem cZ5 : Rough.cZ 5 = 15 / 4 := by
  unfold Rough.cZ
  rw [show ⌊(5 : ℝ)⌋₊ = 5 from Nat.floor_ofNat 5, primes5]
  norm_num

theorem vwVals : SqModel.VwVals := by
  refine ⟨cZ3, cZ5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold SqModel.vw
    rw [cZ3, show ⌊(3 : ℝ)⌋₊ = 3 from Nat.floor_ofNat 3,
      show (Icc 1 3).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (1 : ℤ).natAbs ∧ ¬ p ∣ 1) = {3} by decide]
    norm_num
  · unfold SqModel.vw
    rw [cZ3, show ⌊(3 : ℝ)⌋₊ = 3 from Nat.floor_ofNat 3,
      show (Icc 1 3).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (1 : ℤ).natAbs ∧ ¬ p ∣ 3) = ∅ by decide]
    norm_num
  · unfold SqModel.vw
    rw [cZ5, show ⌊(5 : ℝ)⌋₊ = 5 from Nat.floor_ofNat 5,
      show (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (3 : ℤ).natAbs ∧ ¬ p ∣ 1) = {5} by decide]
    norm_num
  · unfold SqModel.vw
    rw [cZ5, show ⌊(5 : ℝ)⌋₊ = 5 from Nat.floor_ofNat 5,
      show (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (3 : ℤ).natAbs ∧ ¬ p ∣ 5) = ∅ by decide]
    norm_num
  · unfold SqModel.vw
    rw [cZ5, show ⌊(5 : ℝ)⌋₊ = 5 from Nat.floor_ofNat 5,
      show (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (1 : ℤ).natAbs ∧ ¬ p ∣ 1) = {3, 5} by decide]
    norm_num
  · unfold SqModel.vw
    rw [cZ5, show ⌊(5 : ℝ)⌋₊ = 5 from Nat.floor_ofNat 5,
      show (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (1 : ℤ).natAbs ∧ ¬ p ∣ 15) = ∅ by decide]
    norm_num

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  refine Finset.prod_nonneg ?_
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  exact div_nonneg (by linarith) (by linarith)

theorem vwBounds : SqModel.VwBounds := by
  intro ν w N
  have hfac : ∀ p ∈ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ N),
      0 ≤ (1 - 1 / ((p : ℝ) - 1)) ∧ (1 - 1 / ((p : ℝ) - 1)) ≤ 1 := by
    intro p hp
    obtain ⟨hpr, h2, _⟩ := (Finset.mem_filter.1 hp).2
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact h2 (dvd_mul_right 2 _)
    have hp3 : 3 ≤ p := by
      have := hpr.two_le
      omega
    have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hle : 1 / ((p : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    have hnn : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
    exact ⟨by linarith, by linarith⟩
  have h01 := Finset.prod_induction (fun p : ℕ => (1 - 1 / ((p : ℝ) - 1))) (fun y : ℝ => 0 ≤ y ∧ y ≤ 1)
    (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, by
      nlinarith [mul_nonneg (sub_nonneg.2 ha.2) hb.1, hb.2]⟩) ⟨zero_le_one, le_rfl⟩ hfac
  have h0 := h01.1
  have h1 := h01.2
  unfold SqModel.vw
  exact ⟨mul_nonneg (cZ_nonneg w) h0, mul_le_of_le_one_right (cZ_nonneg w) h1⟩

theorem vwFactor : SqModel.VwFactor := by
  intro ν w N hN
  unfold SqModel.vw
  have hsplit : (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ 1) =
      (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ N) ∪
        N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h1, hw⟩, hp, hM, _⟩
      by_cases hd : p ∣ N
      · right
        exact ⟨⟨hp, hd, by omega⟩, (Nat.le_floor_iff' (by omega)).1 hw, hM⟩
      · left
        exact ⟨⟨h1, hw⟩, hp, hM, hd⟩
    · rintro (⟨⟨h1, hw⟩, hp, hM, _⟩ | ⟨⟨hp, _, _⟩, hw, hM⟩)
      · exact ⟨⟨h1, hw⟩, hp, hM, fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)⟩
      · exact ⟨⟨hp.one_lt.le, (Nat.le_floor_iff' hp.ne_zero).2 hw⟩, hp, hM,
          fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)⟩
  have hdisj : Disjoint ((Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ N))
      (N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.1 h1).2.2.2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 h2).1)
  rw [hsplit, Finset.prod_union hdisj, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
  have hone : ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs),
      ((1 - 1 / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    refine Finset.prod_eq_one ?_
    intro p hp
    obtain ⟨hpf, _, hM⟩ := Finset.mem_filter.1 hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact hM (dvd_mul_right 2 _)
    have hp3 : 3 ≤ p := by
      have := hpr.two_le
      omega
    have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [hone, mul_one]

end OwnerSqModelPins
