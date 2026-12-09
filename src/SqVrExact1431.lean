import SqModelPlan

noncomputable section
open Classical Finset
namespace SqVrExact1431

theorem vr_i : ∀ (ν : ℤ) (w : ℝ) (N : ℕ), Rough.cZ w * SqPlan.Gr ν w 1 N = SqModel.vw ν w N := by
  intro ν w N
  unfold SqPlan.Gr SqModel.vw Cof2Plan.M0
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, mul_one]
  constructor
  · rintro ⟨h1, hp, hd⟩
    exact ⟨h1, hp, fun h => hd (dvd_mul_of_dvd_left h _), fun h => hd (dvd_mul_of_dvd_right h _)⟩
  · rintro ⟨h1, hp, h2, h3⟩
    refine ⟨h1, hp, fun h => ?_⟩
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact h2 h
    · exact h3 h
theorem gr_split (ν : ℤ) (w : ℝ) (r N : ℕ) :
    SqPlan.Gr ν w r N = ∏ p ∈ (Icc 1 ⌊w⌋₊).filter
      (fun p : ℕ => p.Prime ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r ∧ ¬ p ∣ N),
        (1 - 1 / ((p : ℝ) - 1)) := by
  unfold SqPlan.Gr
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter]
  by_cases hp : p.Prime
  · simp [hp, hp.dvd_mul, not_or]
  · simp [hp]

theorem gr_factor (ν : ℤ) (w : ℝ) (r N : ℕ) (hN : 1 ≤ N) :
    SqPlan.Gr ν w r N = SqPlan.Gr ν w r 1 *
      ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  rw [gr_split, gr_split]
  have hsplit : (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r ∧ ¬ p ∣ 1) =
      (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r ∧ ¬ p ∣ N) ∪
        N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r) := by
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
  have hdisj : Disjoint ((Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r ∧ ¬ p ∣ N))
      (N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.1 h1).2.2.2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 h2).1)
  rw [hsplit, Finset.prod_union hdisj, mul_assoc, ← Finset.prod_mul_distrib]
  have hone : ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r),
      ((1 - 1 / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    refine Finset.prod_eq_one ?_
    intro p hp
    obtain ⟨hpf, _, hM⟩ := Finset.mem_filter.1 hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact hM (by simp [Cof2Plan.M0, mul_assoc])
    have hp3 : 3 ≤ p := by
      have := hpr.two_le
      omega
    have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [hone, mul_one]

theorem gr_pins : SqPlan.Gr 1 5 1 1 = 3 / 8 ∧ SqPlan.Gr 1 5 3 1 = 3 / 4 ∧
    SqPlan.Gr 1 5 1 15 = 1 ∧ SqPlan.Gr 3 5 1 1 = 3 / 4 := by
  have h5 : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  have h1 : (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2) = {3, 5} := by decide
  have h3 : (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 6) = {5} := by decide
  have h15 : (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 30) = ∅ := by decide
  norm_num [SqPlan.Gr, Cof2Plan.M0, h5, h1, h3, h15]

end SqVrExact1431
