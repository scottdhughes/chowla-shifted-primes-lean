import BandProductPower1030

noncomputable section
open scoped BigOperators
namespace BandPort1030

 theorem nstar_eq (x c κ θ : ℝ) (hc : 1 < c) (hL : 1 ≤ Real.log x) :
    MobPlan.Nstar x κ θ c = count c κ θ (Real.log x) := by
  unfold MobPlan.Nstar
  have hs : {i : ℕ | c * MobPlan.bw x κ c i ≤ Real.log x ^ θ} =
      (↑(Finset.range (count c κ θ (Real.log x))) : Set ℕ) := by
    ext i
    simpa only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_range, MobPlan.bw, width] using
      (CountLocal.count_index c κ θ (Real.log x) hc hL i).symm
  rw [hs, Set.ncard_coe_finset, Finset.card_range]

 theorem band_eq (x c κ : ℝ) (i : ℕ) :
    MobPlan.band x κ c i = primes c (width c κ (Real.log x) i) := rfl

 theorem bandPrimes_eq (x c κ θ : ℝ) (W : Finset (Fin (MobPlan.Nstar x κ θ c))) :
    MobPlan.bandPrimes x κ θ c W = bandUnion c κ (Real.log x) (W.image Fin.val) := by
  classical
  ext p
  simp [MobPlan.bandPrimes, MobPlan.bands, bandUnion, band_eq]

 theorem image_complement {N : ℕ} (T : Finset (Fin N)) :
    (Finset.univ \ T).image Fin.val = Finset.range N \ T.image Fin.val := by
  classical
  ext n
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i.isLt, ?_⟩
    rintro ⟨j, hj, hji⟩
    exact hi (Fin.val_injective hji ▸ hj)
  · rintro ⟨hn, hnot⟩
    refine ⟨⟨n, hn⟩, ?_, rfl⟩
    intro h
    exact hnot ⟨⟨n, hn⟩, h, rfl⟩

 theorem product_bounds (hV : Mob.VThree) (c κ θ ε : ℝ) (K : ℕ)
    (hc : 1 < c) (hκ : 0 < κ) (hκθ : κ < θ) (he : 0 < ε) :
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ x : ℝ, L0 ≤ Real.log x →
      ∀ T : Finset (Fin (MobPlan.Nstar x κ θ c)), T.card ≤ K →
      ∀ r : ℕ, (r = 1 ∨ r = 2) →
      (∏ p ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T),
        (1 - (r : ℝ) / p)) ≤ Real.log x ^ (-(r : ℝ) * MobPlan.gam0 c κ θ + ε) := by
  obtain ⟨L0, hL0, hh⟩ := PowerLocal.power hV c κ θ ε (K+1) hc hκ hκθ he
  refine ⟨L0, hL0, ?_⟩
  intro x hx T hT r hr
  have hL := hL0.trans hx
  have hN := nstar_eq x c κ θ hc hL
  have hsub : T.image Fin.val ⊆ Finset.range (count c κ θ (Real.log x)) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simpa only [Finset.mem_range, ← hN] using j.isLt
  have hcard : (T.image Fin.val).card < K+1 := by
    rw [Finset.card_image_of_injective _ Fin.val_injective]
    omega
  have hf := (hh (Real.log x) hx).2 (T.image Fin.val) hsub hcard r hr
  rw [bandPrimes_eq, image_complement]
  simpa only [euler, retained, ← hN, gamma, MobPlan.gam0] using hf

 theorem count_error (x c κ θ : ℝ) (hc : 1 < c) (hκθ : κ < θ)
    (hL : 1 ≤ Real.log x) :
    |(MobPlan.Nstar x κ θ c : ℝ) -
      (θ - κ) * Real.log (Real.log x) / Real.log (8*c)| ≤ 1 := by
  rw [nstar_eq x c κ θ hc hL]
  have hb := CountLocal.count_bounds c κ θ (Real.log x) hc hκθ hL
  have hr := CountLocal.rho_lt_one c hc
  have hr0 : 0 ≤ rho c := div_nonneg (Real.log_pos hc).le
    (CountLocal.log_ratio_pos c hc).le
  change |(count c κ θ (Real.log x) : ℝ) - t c κ θ (Real.log x)| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end BandPort1030
