import MobBands1017
import AmpBridgeArithmetic1006
import AmpBridgeBounds1006

open scoped BigOperators
open Finset
namespace MobProbe1017
open MobPlan

 theorem part_i (hI : Amp.PartI) :
  ∀ x κ θ c : ℝ, 1 ≤ x → 1 ≤ c → ∀ K : ℕ, 1 ≤ K → ∀ n : ℕ,
    (if K ≤ Amp.varpi (bands x κ θ c) n then (1 : ℚ) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin (Nstar x κ θ c))).powersetCard K, Amp.F (bands x κ θ c) T n := by
  intro x κ θ c hx hc K hK n
  exact hI _ _ (prime_bands x κ θ c) (disjoint_bands x κ θ c hx hc) K hK n

 theorem part_ii (hII : Amp.PartII) :
  ∀ x κ θ c : ℝ, 1 ≤ x → 1 ≤ c → ∀ (T : Finset (Fin (Nstar x κ θ c))) (X : Dirty.Data), 1 ≤ T.card →
    TData x κ θ c T X → ∀ f : ℕ → ℂ, Mob.MultD f → ∀ N : ℕ, Amp.NoSelectedSquare (bands x κ θ c) T N →
      f N * ((Amp.F (bands x κ θ c) T N : ℚ) : ℂ) = TypeI.Fb X (EngineEnd.sig f) (gamT x κ θ c T f) N := by
  intro x κ θ c hx hc T X hT ht f hf N hs
  obtain ⟨e, he⟩ := tdata_equiv x κ θ c T X ht
  exact AmpBridgeArithmetic1006.exactBridge hII _ _ (prime_bands x κ θ c)
    (disjoint_bands x κ θ c hx hc) T hT X e he f hf N hs

lemma prod_indicator_zero_one {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∏ i ∈ s, if P i then (1 : ℚ) else 0) = 0 ∨ (∏ i ∈ s, if P i then (1 : ℚ) else 0) = 1 := by
  classical
  by_cases h : ∀ i ∈ s, P i
  · right
    apply prod_eq_one
    intro i hi
    simp [h i hi]
  · left
    push_neg at h
    obtain ⟨i, hi, hp⟩ := h
    apply prod_eq_zero hi
    simp [hp]

lemma F_zero_one {N : ℕ} (B : Fin N → Finset ℕ) (T : Finset (Fin N)) (n : ℕ) :
    Amp.F B T n = 0 ∨ Amp.F B T n = 1 := by
  classical
  rcases prod_indicator_zero_one T (fun i => 1 ≤ Amp.omega B i n) with h | h
  · left; simp [Amp.F, h]
  · rcases prod_indicator_zero_one (Amp.before T) (fun i => Amp.omega B i n = 0) with hh | hh
    · left; simp [Amp.F, hh]
    · right; simp [Amp.F, h, hh]

 theorem part_iii (hIII : Amp.PartIII) :
  ∀ x κ θ c : ℝ, 1 ≤ x → 1 ≤ c → ∀ (T : Finset (Fin (Nstar x κ θ c))) (X : Dirty.Data), 1 ≤ T.card →
    TData x κ θ c T X → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      (∀ N : ℕ, ‖TypeI.Fb X (EngineEnd.sig f) (gamT x κ θ c T f) N‖ ≤ 1) ∧
      (∀ N : ℕ, Amp.F (bands x κ θ c) T N = 0 ∨ Amp.F (bands x κ θ c) T N = 1) ∧
      (∀ h : ℕ, ‖gamT x κ θ c T f h‖ ≤ 1) := by
  intro x κ θ c hx hc T X hT ht f hf
  obtain ⟨e, he⟩ := tdata_equiv x κ θ c T X ht
  refine ⟨?_, F_zero_one _ T, ?_⟩
  · intro N
    apply (AmpBridgeBounds1006.fb_norm_le _ T (prime_bands x κ θ c)
      (disjoint_bands x κ θ c hx hc) X e he f hf N).trans
    exact_mod_cast hIII _ _ (prime_bands x κ θ c) (disjoint_bands x κ θ c hx hc) T.card hT T rfl N
  · exact AmpBridgeLocal1006.gammaBound _ _ T f hf

 theorem part_v :
  ∀ x κ θ c : ℝ, 1 < x → 0 < κ → 1 ≤ c →
    (∀ (W : Finset (Fin (Nstar x κ θ c))) (p : ℕ), p ∈ bandPrimes x κ θ c W →
      p.Prime ∧ Real.exp (Real.log x ^ κ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ)) ∧
    Amp.PrimeBands (bands x κ θ c) ∧ Amp.DisjointBands (bands x κ θ c) ∧
    ∀ T : Finset (Fin (Nstar x κ θ c)), (∃ X : Dirty.Data, TData x κ θ c T X) ∧
      ∀ X : Dirty.Data, TData x κ θ c T X →
        X.K = T.card ∧ (∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j)) ∧
          ∀ i : Fin X.K, Dirty.P X i ⊆ bandPrimes x κ θ c T := by
  intro x κ θ c hx hk hc
  refine ⟨band_primes_bounds x κ θ c hx hc, prime_bands x κ θ c,
    disjoint_bands x κ θ c hx.le hc, ?_⟩
  intro T
  refine ⟨tdata_exists x κ θ c T, ?_⟩
  intro X ht
  exact ⟨tdata_card x κ θ c T X ht, tdata_disjoint x κ θ c hx.le hc T X ht,
    tdata_subset x κ θ c T X ht⟩


end MobProbe1017
