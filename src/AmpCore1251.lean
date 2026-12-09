import WeightedPlan
import AmpBridgeArithmetic1006
import AmpResults243

namespace Sol1251Amp
open Finset AmpBridgeLocal1006 AmpBridgeArithmetic1006

theorem mult_prodW {α : Type*} [DecidableEq α] (f : ℕ → ℂ) (hf : Weighted.MultC f)
    (s : Finset α) (v : α → ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (v i) (v j)) :
    f (∏ i ∈ s, v i) = ∏ i ∈ s, f (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [hf.1]
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, hf.2]
    · rw [ih]
      intro i hi j hj hij
      exact hc i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    · apply Nat.Coprime.prod_right
      intro j hj
      exact hc a (mem_insert_self _ _) j (mem_insert_of_mem hj) (by
        intro haj
        subst j
        exact ha hj)

theorem sig_choiceW {N : ℕ} {bands : Fin N → Finset ℕ} {T : Finset (Fin N)}
    (hp : Amp.PrimeBands bands) (hd : Amp.DisjointBands bands)
    {u : ∀ i ∈ T, ℕ} (hu : u ∈ T.pi bands) (f : ℕ → ℂ) (hf : Weighted.MultC f) :
    EngineEnd.sig f (∏ i ∈ T.attach, u i.val i.property) =
      f (∏ i ∈ T.attach, u i.val i.property) := by
  classical
  unfold EngineEnd.sig
  rw [primeFactors_choice hp hu, prod_image]
  · symm
    apply mult_prodW f hf
    intro i hi j hj hij
    exact choice_coprime hp hd hu i j hij
  · intro i hi j hj hij
    apply Subtype.ext
    by_contra hne
    exact Amp.choice_ne hd hu hu i.property j.property hne hij

theorem sig_cofactorW {N : ℕ} {bands : Fin N → Finset ℕ} {T : Finset (Fin N)}
    (hp : Amp.PrimeBands bands) (hd : Amp.DisjointBands bands)
    (f : ℕ → ℂ) (hf : Weighted.MultC f) {n a : ℕ} (ha : a ∈ Amp.A bands T)
    (had : a ∣ n) (hs : Amp.NoSelectedSquare bands T n) :
    EngineEnd.sig f a * f (n / a) = f n := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
  rw [sig_choiceW hp hd hu f hf, ← hf.2 _ _ (choice_coprime_cofactor hp hu had hs)]
  rw [Nat.mul_div_cancel' had]

theorem exactW {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N))
    (hp : Amp.PrimeBands bands) (hd : Amp.DisjointBands bands)
    (X : Dirty.Data) (e : Fin X.K ≃ T) (he : ∀ i, Dirty.P X i = bands (e i).val)
    (f : ℕ → ℂ) (hf : Weighted.MultC f) (n : ℕ) (hs : Amp.NoSelectedSquare bands T n) :
    f n * (Amp.F bands T n : ℂ) =
      TypeI.Fb X (EngineEnd.sig f) (AmpBridgeDraft1006.gamma bands T f) n := by
  have hF := Amp.divisorSum_identity N bands hp hd T n hs
  unfold TypeI.Fb
  rw [sum_reindex e he hp hd (fun a => if a ∣ n then
    EngineEnd.sig f a * AmpBridgeDraft1006.gamma bands T f (n / a) else 0)]
  rw [hF]
  unfold Amp.divisorSum Amp.selectedDivisors
  push_cast
  rw [mul_sum, sum_filter]
  apply sum_congr rfl
  intro a ha
  by_cases hdiv : a ∣ n
  · simp only [hdiv, if_true, AmpBridgeDraft1006.gamma]
    rw [← mul_assoc, sig_cofactorW hp hd f hf ha hdiv hs]
  · simp [hdiv]

theorem sig_selected_bound (hDC : WPlan.DCFacts) {N : ℕ} {bands : Fin N → Finset ℕ}
    {T : Finset (Fin N)} (hp : Amp.PrimeBands bands) (hd : Amp.DisjointBands bands)
    (C : ℕ) (f : ℕ → ℂ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ))
    {a : ℕ} (ha : a ∈ Amp.A bands T) : ‖EngineEnd.sig f a‖ ≤ (C : ℝ) ^ T.card := by
  classical
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
  unfold EngineEnd.sig
  rw [primeFactors_choice hp hu, prod_image]
  · rw [norm_prod]
    calc
      _ ≤ ∏ _i ∈ T.attach, (C : ℝ) := by
        apply prod_le_prod₀
        · intro i hi
          exact norm_nonneg _
        · intro i hi
          have hprime : (u i.val i.property).Prime :=
            hp i.val _ (mem_pi.mp hu i.val i.property)
          have htau := hDC.2.2.1 C _ hprime
          simpa only [htau] using hf _ hprime.one_le
      _ = (C : ℝ) ^ T.card := by simp
  · intro i hi j hj hij
    apply Subtype.ext
    by_contra hne
    exact Amp.choice_ne hd hu hu i.property j.property hne hij

theorem quotient_bound (hDC : WPlan.DCFacts) (C : ℕ) (hC : 1 ≤ C)
    (n a : ℕ) (hn : 1 ≤ n) (ha : a ∣ n) :
    (TypeI.tau C (n / a) : ℝ) ≤ (TypeI.tau C n : ℝ) := by
  have hapos : 1 ≤ a := by
    have : a ≠ 0 := by
      intro h
      have : n = 0 := by simpa [h] using ha
      omega
    omega
  have hq : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha) hapos
  have hm := hDC.2.2.2.1 C (n / a) a hC hq hapos
  rw [Nat.div_mul_cancel ha] at hm
  exact_mod_cast hm

end Sol1251Amp
