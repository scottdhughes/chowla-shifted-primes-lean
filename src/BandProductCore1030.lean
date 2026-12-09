import BandProductDraft1030

noncomputable section
open scoped BigOperators

namespace BandPort1030.Core

theorem mem_primes (c w : ℝ) (p : ℕ) : p ∈ primes c w ↔
    p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w) := by
  simp only [primes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hp, hprime, hlow⟩
    exact ⟨hprime, hlow, (Nat.le_floor_iff (Real.exp_pos _).le).mp hp⟩
  · rintro ⟨hprime, hlow, hupp⟩
    exact ⟨(Nat.le_floor_iff (Real.exp_pos _).le).mpr hupp, hprime, hlow⟩

theorem sum_primes (c w : ℝ) :
    (∑ p ∈ primes c w, (1 : ℝ) / p) = Band.Vsum c w := rfl

theorem width_zero (c κ L : ℝ) : width c κ L 0 = L ^ κ := by
  simp [width]

theorem width_succ (c κ L : ℝ) (i : ℕ) :
    width c κ L (i + 1) = 8 * c * width c κ L i := by
  simp only [width, pow_succ]
  ring

/-- Any finite product of nonnegative `1-u` factors has this one-sided comparison. -/
theorem finite_upper (P : Finset ℕ) (r : ℝ)
    (hP : ∀ p ∈ P, 0 ≤ 1 - r / (p : ℝ)) :
    (∏ p ∈ P, (1 - r / (p : ℝ))) ≤
      Real.exp (-r * ∑ p ∈ P, (1 : ℝ) / p) := by
  calc
    _ ≤ ∏ p ∈ P, Real.exp (-r / (p : ℝ)) := by
      apply Finset.prod_le_prod₀ hP
      intro p hp
      simpa only [neg_div, sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-r / (p : ℝ))
    _ = Real.exp (∑ p ∈ P, -r / (p : ℝ)) := (Real.exp_sum _ _).symm
    _ = _ := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring

theorem one_band : OneBandStatement := by
  intro c w r hr hw
  have hnonneg : ∀ p ∈ primes c w, 0 ≤ 1 - r / (p : ℝ) := by
    intro p hp
    have hp' := (mem_primes c w p).mp hp
    have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp'.1.pos
    have hle : r ≤ (p : ℝ) := hw.trans hp'.2.1.le
    exact sub_nonneg.mpr ((div_le_one hpos).mpr hle)
  constructor
  · exact Finset.prod_nonneg hnonneg
  · simpa only [euler, sum_primes] using finite_upper (primes c w) r hnonneg

theorem one_band_from_lower (c w r eps : ℝ) (hr : 0 ≤ r)
    (hw : r ≤ Real.exp w) (hV : Real.log c - eps ≤ Band.Vsum c w) :
    euler r (primes c w) ≤ Real.exp (-r * (Real.log c - eps)) := by
  apply (one_band c w r hr hw).2.trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hV (neg_nonpos.mpr hr)

theorem vthree_lower (h : Mob.VThree) (c eps : ℝ) (hc : 1 < c) (heps : 0 < eps) :
    ∃ W0 : ℝ, ∀ w : ℝ, W0 ≤ w → Real.log c - eps ≤ Band.Vsum c w := by
  obtain ⟨W0, hW⟩ := h c hc eps heps
  refine ⟨W0, ?_⟩
  intro w hw
  have hlow := (abs_le.mp (hW w hw)).1
  linarith

theorem count_floor_index (c κ θ L : ℝ) (i : ℕ) :
    i < count c κ θ L ↔ (i : ℝ) ≤ t c κ θ L - rho c := by
  rw [count, Nat.lt_iff_add_one_le, Nat.le_floor_iff' (Nat.succ_ne_zero i)]
  push_cast
  constructor <;> intro h <;> linarith

theorem count_lower (c κ θ L : ℝ) :
    t c κ θ L - rho c < (count c κ θ L : ℝ) := by
  have h := Nat.sub_one_lt_floor (1 + t c κ θ L - rho c)
  simpa only [count] using (show t c κ θ L - rho c <
    (⌊1 + t c κ θ L - rho c⌋₊ : ℝ) by linarith)

theorem count_upper (c κ θ L : ℝ) (harg : 0 ≤ 1 + t c κ θ L - rho c) :
    (count c κ θ L : ℝ) ≤ t c κ θ L + 1 - rho c := by
  have h := Nat.floor_le harg
  simpa only [count, add_comm 1 (t c κ θ L)] using h

theorem retained_card (c κ θ L : ℝ) (T : Finset ℕ)
    (hT : T ⊆ Finset.range (count c κ θ L)) :
    (retained c κ θ L T).card = count c κ θ L - T.card := by
  simp only [retained, Finset.card_sdiff_of_subset hT, Finset.card_range]

theorem pins_one : euler 1 {3, 5, 7} = (16 : ℝ) / 35 := by
  norm_num [euler]

theorem pins_two : euler 2 {3, 5, 7} = (1 : ℝ) / 7 := by
  norm_num [euler]

end BandPort1030.Core
