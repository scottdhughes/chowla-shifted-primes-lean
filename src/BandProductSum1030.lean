import BandProductBridge1030

noncomputable section
open scoped BigOperators
namespace BandPort1030

 theorem width_sum_bound (c κ L : ℝ) (hc : 1 < c) (hL : 1 ≤ L) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), c * width c κ L i) ≤ 2 * (c * width c κ L n) := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hw := FactorLocal.width_pos c κ L hc hL 0
    have hcw : 0 ≤ c * width c κ L 0 := mul_nonneg (by linarith) hw.le
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hw := FactorLocal.width_pos c κ L hc hL n
    have hcw : 0 ≤ c * width c κ L n := mul_nonneg (by linarith) hw.le
    have hg : 2 * (c * width c κ L n) ≤ c * width c κ L (n+1) := by
      rw [Core.width_succ]
      nlinarith [mul_nonneg (show 0 ≤ 8*c-2 by linarith) hcw]
    linarith

 theorem width_sum_count (c κ θ L : ℝ) (hc : 1 < c) (hL : 1 ≤ L) :
    (∑ i ∈ Finset.range (count c κ θ L), c * width c κ L i) ≤ 2 * L^θ := by
  cases hn : count c κ θ L with
  | zero => simp only [Finset.sum_range_zero]; positivity
  | succ n =>
    have hi : n < count c κ θ L := by omega
    have hb := (CountLocal.count_index c κ θ L hc hL n).mp hi
    exact (width_sum_bound c κ L hc hL n).trans (by linarith)

 theorem log_sum_one (c w B : ℝ) (hcw : 0 ≤ c*w) (hV : Band.Vsum c w ≤ B) :
    (∑ p ∈ primes c w, Real.log p / p) ≤ (c*w) * B := by
  calc
    _ ≤ ∑ p ∈ primes c w, (c*w) * ((1 : ℝ)/p) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpprime, hpl, hpu⟩ := (Core.mem_primes c w p).mp hp
      have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hpprime.pos
      have hlog : Real.log p ≤ c*w := (Real.log_le_iff_le_exp hp0).mpr hpu
      have hm := div_le_div_of_nonneg_right hlog hp0.le
      simpa only [mul_one_div] using hm
    _ = (c*w) * Band.Vsum c w := by rw [← Finset.mul_sum, Core.sum_primes]
    _ ≤ _ := mul_le_mul_of_nonneg_left hV hcw

 theorem log_sum_bounds (hV : Mob.VThree) (c κ θ : ℝ) (hc : 1 < c) (hκ : 0 < κ) :
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ x : ℝ, L0 ≤ Real.log x →
      (∑ p ∈ MobPlan.bandPrimes x κ θ c Finset.univ, Real.log p / p) ≤
        (2 * (Real.log c + 1)) * Real.log x ^ θ := by
  classical
  obtain ⟨W0, hW0⟩ := hV c hc 1 (by norm_num)
  let W := max 1 W0
  let L0 := max 1 (Real.exp (Real.log W / κ))
  refine ⟨L0, le_max_left _ _, ?_⟩
  intro x hx
  have hL : 1 ≤ Real.log x := (le_max_left _ _).trans hx
  have hLW : W ≤ Real.log x ^ κ := UniformLocal.rpow_ge_threshold κ (Real.log x) W hκ hL
    (le_max_left _ _) ((le_max_right _ _).trans hx)
  have hN := nstar_eq x c κ θ hc hL
  have hI : (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).image Fin.val =
      Finset.range (count c κ θ (Real.log x)) := by
    simpa [hN] using (image_complement (∅ : Finset (Fin (MobPlan.Nstar x κ θ c))))
  rw [bandPrimes_eq, hI, bandUnion]
  have hd : (↑(Finset.range (count c κ θ (Real.log x))) : Set ℕ).PairwiseDisjoint
      (fun i => primes c (width c κ (Real.log x) i)) := by
    intro i hi j hj hij
    exact FactorLocal.bands_disjoint c κ (Real.log x) hc hL i j hij
  rw [Finset.sum_biUnion hd]
  calc
    _ ≤ ∑ i ∈ Finset.range (count c κ θ (Real.log x)),
        (c * width c κ (Real.log x) i) * (Real.log c + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      apply log_sum_one
      · exact mul_nonneg (by linarith) (FactorLocal.width_pos c κ (Real.log x) hc hL i).le
      · have hwi : W0 ≤ width c κ (Real.log x) i := by
          calc
            W0 ≤ W := le_max_right _ _
            _ ≤ Real.log x ^ κ := hLW
            _ = width c κ (Real.log x) 0 := (Core.width_zero c κ (Real.log x)).symm
            _ ≤ _ := FactorLocal.width_le c κ (Real.log x) hc hL 0 i (Nat.zero_le _)
        have hh := (abs_le.mp (hW0 _ hwi)).2
        linarith
    _ = (∑ i ∈ Finset.range (count c κ θ (Real.log x)), c * width c κ (Real.log x) i) *
        (Real.log c + 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * Real.log x ^ θ) * (Real.log c + 1) := mul_le_mul_of_nonneg_right
        (width_sum_count c κ θ (Real.log x) hc hL) (by linarith [Real.log_pos hc])
    _ = _ := by ring

end BandPort1030
