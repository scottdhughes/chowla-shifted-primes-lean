import RoughCount1564

namespace RoughExtras1564
open Finset Filter RoughCount1564

/-- PP has precisely the intended prime-counting mass at the two heights. -/
lemma PP_card_primeCounting (ν : ℤ) (x : ℝ) (h : (ν.natAbs : ℝ) ≤ x) :
    ((PP ν x).card : ℝ) = (Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting ν.natAbs := by
  simpa only [ModuliLowAux1533.piAP_one, Nat.floor_natCast] using PP_card ν x h

/-- The same level estimate absorbs any fixed logarithmic power, in particular L^4. -/
theorem uniform_level_log_power (B s T : ℝ) (hs : 0 ≤ s) :
    ∀ᶠ x : ℝ in atTop, ∀ Z : ℝ, 2 ≤ Z → Z ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
      ModuliAux.cutoff Z ^ s * Real.log x^T ≤ Real.sqrt x / Real.log x ^ B := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), uniform_level (B+T) s hs]
    with x hx hZ Z hZlo hZhi
  have hL : 0 < Real.log x := Real.log_pos hx
  have h := hZ Z hZlo hZhi
  rw [Real.rpow_add hL] at h
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL B)).mpr
  have h' := (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hL B)
    (Real.rpow_pos_of_pos hL T))).mp h
  nlinarith only [h']

open Classical in
/-- Explicit public form with no auxiliary PP, shift, density or cutoff in the conclusion. -/
theorem rough_count_explicit (hBV : BV.BVIn) (hLower : FundLemma.Lower)
    (hUpper : FundLemma.Upper) (hBand : Moduli.BandEst) :
    ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ C x1 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x1 ≤ x →
      ∀ Z : ℝ, 2 ≤ Z → Z ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
      let PP := (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ ν.natAbs < p)
      let g : ℕ → ℝ := fun q => if (q : ℤ) ∣ ν then 0 else 1 / ((q : ℝ)-1)
      let z : ℝ := ((⌊Z⌋₊ + 1 : ℕ) : ℝ)
      let R : ℝ := ((PP.filter fun p : ℕ => Par2.Rough Z ((p : ℤ) + ν).toNat).card : ℝ)
      PP.card * FundLemma.V g z * (1-Real.exp (-2)) - C*x/Real.log x^3 ≤ R ∧
      R ≤ PP.card * FundLemma.V g z * (1+Real.exp (-2)) + C*x/Real.log x^3 := by
  intro ν hν he
  obtain ⟨C,x1,hC,h⟩ := rough_count hBV hLower hUpper hBand ν hν he
  refine ⟨C,x1,hC,?_⟩
  intro x hx Z hZ hZhi
  have hg : RoughCount1564.density ν =
      (fun q : ℕ => if (q : ℤ) ∣ ν then (0 : ℝ) else 1 / ((q : ℝ)-1)) := by
    funext q
    by_cases hd : (q : ℤ) ∣ ν <;> simp [RoughCount1564.density, hd]
  have hb := h x hx Z hZ hZhi
  rw [hg] at hb
  simpa only [RoughCount1564.rough, RoughCount1564.PP_explicit, RoughCount1564.shift,
    ModuliAux.cutoff] using hb

-- Concrete controls: each uses the definitions, independent of the analytic hypotheses.
theorem pp_control : PP (-2) 14 = {3,5,7,11,13} := by
  rw [PP_explicit]
  norm_num
  decide

theorem shift_control : shift (-2) 3 = 1 ∧ shift 2 3 = 5 := by decide

theorem cutoff_control : Par2.Rough (5/2) 15 ∧ ¬ Par2.Rough 3 15 := by
  have h : Nat.primeFactors 15 = {3,5} := by norm_num [Nat.primeFactors]
  norm_num [Par2.Rough, h]

theorem unit_control : ∀ Z : ℝ, Par2.Rough Z 1 := by simp [Par2.Rough]

theorem zero_requires_exclusion : Par2.Rough 2 0 ∧ ¬ (∀ p ∈ FundLemma.primesLT 3, ¬ p ∣ 0) := by
  have h : FundLemma.primesLT 3 = {2} := by
    norm_num [FundLemma.primesLT]
    decide
  simp [Par2.Rough, h]

theorem odd_density_fails : density 1 2 = 1 ∧ ¬ density 1 2 < 1 := by
  norm_num [density]

theorem deficient_upper_level : (3 : ℝ)^(10 : ℝ) < 3^(11 : ℝ) := by
  norm_num

end RoughExtras1564
