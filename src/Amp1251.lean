import AmpCore1251
import MobBands1017

namespace Sol1251Amp
open Finset AmpBridgeLocal1006

theorem fb_boundW (hDC : WPlan.DCFacts) {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (hp : Amp.PrimeBands bands) (hd : Amp.DisjointBands bands)
    (X : Dirty.Data) (e : Fin X.K ≃ T) (he : ∀ i, Dirty.P X i = bands (e i).val)
    (C : ℕ) (f : ℕ → ℂ) (hC : 1 ≤ C)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ)) (n : ℕ) (hn : 1 ≤ n) :
    ‖TypeI.Fb X (EngineEnd.sig f) (AmpBridgeDraft1006.gamma bands T f) n‖ ≤
      (C : ℝ) ^ T.card * (TypeI.tau C n : ℝ) := by
  classical
  let B : ℝ := (C : ℝ) ^ T.card * (TypeI.tau C n : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  unfold TypeI.Fb
  rw [sum_reindex e he hp hd (fun a => if a ∣ n then
    EngineEnd.sig f a * AmpBridgeDraft1006.gamma bands T f (n / a) else 0)]
  calc
    _ ≤ ∑ a ∈ Amp.A bands T,
        ‖if a ∣ n then EngineEnd.sig f a * AmpBridgeDraft1006.gamma bands T f (n / a) else 0‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a ∈ Amp.A bands T,
        if a ∣ n then B * |(Amp.rho bands T (n / a) : ℝ)| else 0 := by
      apply sum_le_sum
      intro a ha
      by_cases hdiv : a ∣ n
      · simp only [hdiv, if_true]
        have hapos : 1 ≤ a := by
          have : a ≠ 0 := by
            intro h
            have : n = 0 := by simpa [h] using hdiv
            omega
          omega
        have hq : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hapos
        have hcoef : ‖EngineEnd.sig f a‖ * ‖f (n / a)‖ ≤ B := by
          exact mul_le_mul (sig_selected_bound hDC hp hd C f hf ha)
            ((hf _ hq).trans (quotient_bound hDC C hC n a hn hdiv))
            (norm_nonneg _) (by positivity)
        have hb := mul_le_mul_of_nonneg_right hcoef (abs_nonneg (Amp.rho bands T (n / a) : ℝ))
        simpa only [AmpBridgeDraft1006.gamma, norm_mul, Complex.norm_ratCast, mul_assoc] using hb
      · simp [hdiv]
    _ = B * (Amp.absDivisorSum bands T n : ℝ) := by
      unfold Amp.absDivisorSum Amp.selectedDivisors
      push_cast
      rw [mul_sum, sum_filter]
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Amp.absDivisorSum_bound N bands hp hd T n) hB
    _ = (C : ℝ) ^ T.card * (TypeI.tau C n : ℝ) := mul_one B

theorem errorW (hDC : WPlan.DCFacts) {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (hp : Amp.PrimeBands bands) (hd : Amp.DisjointBands bands)
    (X : Dirty.Data) (e : Fin X.K ≃ T) (he : ∀ i, Dirty.P X i = bands (e i).val)
    (C : ℕ) (f : ℕ → ℂ) (hC : 1 ≤ C)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ)) (n : ℕ) (hn : 1 ≤ n) :
    ‖f n * (Amp.F bands T n : ℂ) -
        TypeI.Fb X (EngineEnd.sig f) (AmpBridgeDraft1006.gamma bands T f) n‖ ≤
      (1 + (C : ℝ) ^ T.card) * (TypeI.tau C n : ℝ) := by
  have hF : ‖f n * (Amp.F bands T n : ℂ)‖ ≤ (TypeI.tau C n : ℝ) := by
    rw [norm_mul]
    calc
      _ ≤ ‖f n‖ * 1 := mul_le_mul_of_nonneg_left
        (rat_norm_le_one (F_bounds bands T n)) (norm_nonneg _)
      _ ≤ (TypeI.tau C n : ℝ) := by simpa using hf n hn
  calc
    _ ≤ ‖f n * (Amp.F bands T n : ℂ)‖ +
        ‖TypeI.Fb X (EngineEnd.sig f) (AmpBridgeDraft1006.gamma bands T f) n‖ := norm_sub_le _ _
    _ ≤ (TypeI.tau C n : ℝ) + (C : ℝ) ^ T.card * (TypeI.tau C n : ℝ) :=
      add_le_add hF (fb_boundW hDC bands T hp hd X e he C f hC hf n hn)
    _ = (1 + (C : ℝ) ^ T.card) * (TypeI.tau C n : ℝ) := by ring

theorem gammaW (x κ θ c : ℝ) (T : Finset (Fin (MobPlan.Nstar x κ θ c)))
    (f : ℕ → ℂ) (G : ℕ → ℝ) (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ G n)
    (h : ℕ) (hh : 1 ≤ h) : ‖MobPlan.gamT x κ θ c T f h‖ ≤ G h := by
  unfold MobPlan.gamT
  rw [norm_mul]
  calc
    _ ≤ ‖f h‖ * 1 := mul_le_mul_of_nonneg_left
      (rat_norm_le_one (rho_bounds _ T h)) (norm_nonneg _)
    _ ≤ G h := by simpa using hf h hh

theorem main (hDC : WPlan.DCFacts) : WPlan.AmpW := by
  refine ⟨?_, ?_, gammaW⟩
  · intro x κ θ c hx hc T X _ ht f hf n hs
    obtain ⟨e, he⟩ := MobProbe1017.tdata_equiv x κ θ c T X ht
    exact exactW _ T (MobProbe1017.prime_bands x κ θ c)
      (MobProbe1017.disjoint_bands x κ θ c hx hc) X e he f hf n hs
  · intro x κ θ c hx hc T X _ ht C f hC hf n hn
    obtain ⟨e, he⟩ := MobProbe1017.tdata_equiv x κ θ c T X ht
    exact errorW hDC _ T (MobProbe1017.prime_bands x κ θ c)
      (MobProbe1017.disjoint_bands x κ θ c hx hc) X e he C f hC hf n hn

end Sol1251Amp
