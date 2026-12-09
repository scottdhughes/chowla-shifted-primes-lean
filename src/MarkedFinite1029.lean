import FiniteGlue1029

open scoped BigOperators
open Finset
open Classical
namespace MobRootLocal1029

/-- One selected set: exact character reduction plus the exceptional-square error. -/
theorem one_selected_set
    (hAmp : MobPlan.AmpBridge) (hForms : MobPlan.FormsReduction)
    (x κ θ c : ℝ) (hx : 1 ≤ x) (hc : 1 ≤ c)
    (a1 a2 : ℕ) (b1 b2 : ℤ) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (Y1 Y2 : ℕ) (hbase : 0 ≤ (a2 : ℤ) * (Y1 : ℤ) + b2)
    (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data)
    (hT : 1 ≤ T.card) (hX : MobPlan.TData x κ θ c T X)
    (hdisj : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j))
    (hcop : ∀ i : Fin X.K, ∀ p ∈ Dirty.P X i, ¬ p ∣ a2)
    (f g : ℕ → ℂ) (hf : Mob.MultD f) (hg : ∀ n, ‖g n‖ ≤ 1)
    (U E : ℝ) (hU : 0 ≤ U)
    (hbad : (((Ioc Y1 Y2).filter (fun n : ℕ =>
      ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T
        (((a2 : ℤ) * (n : ℤ) + b2).toNat))).card : ℝ) ≤ E)
    (hbound : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ a2),
      ‖∑ N ∈ Ioc ((a1 : ℤ) * (Y1 : ℤ) + b1) ((a1 : ℤ) * (Y2 : ℤ) + b1),
        Mob.atInt g N *
          TypeI.Fb X (EngineEnd.sig (MobPlan.xiPsi f ψ))
            (MobPlan.gamR (MobPlan.dil a1 a2) a2 b2 r (MobPlan.gamT x κ θ c T f))
            (((MobPlan.dil a2 a1 : ℤ) * N - MobPlan.Delta a1 a2 b1 b2).toNat)‖ ≤ U) :
    ‖∑ n ∈ Ioc Y1 Y2,
      Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) *
        (f (((a2 : ℤ) * (n : ℤ) + b2).toNat) *
          (Amp.F (MobPlan.bands x κ θ c) T (((a2 : ℤ) * (n : ℤ) + b2).toNat) : ℂ))‖ ≤
      (a2 : ℝ) * U + 2 * E := by
  classical
  let N (n : ℕ) := ((a2 : ℤ) * (n : ℤ) + b2).toNat
  let G (n : ℕ) := Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1)
  let γ := MobPlan.gamT x κ θ c T f
  let u (n : ℕ) := G n * (f (N n) * (Amp.F (MobPlan.bands x κ θ c) T (N n) : ℂ))
  let v (n : ℕ) := G n * TypeI.Fb X (EngineEnd.sig f) γ (N n)
  obtain ⟨hFb, hF, hγ⟩ := hAmp.2.2.1 x κ θ c hx hc T X hT hX f hf.2.2
  have hdiff : ‖(∑ n ∈ Ioc Y1 Y2, u n) - ∑ n ∈ Ioc Y1 Y2, v n‖ ≤ 2 * E := by
    refine (sum_norm_bad (Ioc Y1 Y2)
      (fun n => Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (N n)) u v ?_ ?_ ?_).trans ?_
    · intro n hn hp
      exact congrArg (fun z : ℂ => G n * z)
        (hAmp.2.1 x κ θ c hx hc T X hT hX f hf (N n) hp)
    · intro n hn
      dsimp [u]
      rw [norm_mul]
      have hinner : ‖f (N n) * (Amp.F (MobPlan.bands x κ θ c) T (N n) : ℂ)‖ ≤ 1 := by
        rcases hF (N n) with hz | ho
        · simp [hz]
        · simpa [ho] using hf.2.2 (N n)
      simpa using mul_le_mul (atInt_disc g hg _) hinner (norm_nonneg _) zero_le_one
    · intro n hn
      dsimp [v]
      rw [norm_mul]
      simpa [γ] using mul_le_mul (atInt_disc g hg _) (hFb (N n)) (norm_nonneg _) zero_le_one
    · exact mul_le_mul_of_nonneg_left hbad (by norm_num)
  have hv : ‖∑ n ∈ Ioc Y1 Y2, v n‖ ≤ (a2 : ℝ) * U := by
    change ‖∑ n ∈ Ioc Y1 Y2, Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) *
      TypeI.Fb X (EngineEnd.sig f) γ (N n)‖ ≤ _
    rw [(hForms a1 a2 b1 b2 ha1 ha2).2 X hdisj hcop f γ g Y1 Y2 hbase]
    exact coefficient_sum_bound _ univ _ _ (a2 : ℝ) U (by positivity)
      (hForms a1 a2 b1 b2 ha1 ha2).1 hU (fun r hr ψ hψ => hbound r ψ)
  have heq : (∑ n ∈ Ioc Y1 Y2, u n) =
      ((∑ n ∈ Ioc Y1 Y2, u n) - ∑ n ∈ Ioc Y1 Y2, v n) + ∑ n ∈ Ioc Y1 Y2, v n := by abel
  change ‖∑ n ∈ Ioc Y1 Y2, u n‖ ≤ _
  rw [heq]
  exact (norm_add_le _ _).trans (by linarith)

/-- Summation of the selected-set bound, retaining both exceptional-set terms. -/
theorem high_marked_bound
    (hAmp : MobPlan.AmpBridge) (hForms : MobPlan.FormsReduction)
    (x κ θ c : ℝ) (hx : 1 < x) (hκ : 0 < κ) (hc : 1 ≤ c)
    (a1 a2 : ℕ) (b1 b2 : ℤ) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (Y1 Y2 K : ℕ) (hK : 1 ≤ K) (hbase : 0 ≤ (a2 : ℤ) * (Y1 : ℤ) + b2)
    (hcop : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ, ¬ p ∣ a2)
    (f g : ℕ → ℂ) (hf : Mob.MultD f) (hg : ∀ n, ‖g n‖ ≤ 1)
    (U E R : ℝ) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hcount : (((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K).card : ℝ) ≤ R)
    (hbad : ∀ T : Finset (Fin (MobPlan.Nstar x κ θ c)),
      (((Ioc Y1 Y2).filter (fun n : ℕ =>
        ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T
          (((a2 : ℤ) * (n : ℤ) + b2).toNat))).card : ℝ) ≤ E)
    (hbound : ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data),
      T.card = K → MobPlan.TData x κ θ c T X →
      ∀ (r : ℕ) (ψ : DirichletCharacter ℂ a2),
      ‖∑ N ∈ Ioc ((a1 : ℤ) * (Y1 : ℤ) + b1) ((a1 : ℤ) * (Y2 : ℤ) + b1),
        Mob.atInt g N *
          TypeI.Fb X (EngineEnd.sig (MobPlan.xiPsi f ψ))
            (MobPlan.gamR (MobPlan.dil a1 a2) a2 b2 r (MobPlan.gamT x κ θ c T f))
            (((MobPlan.dil a2 a1 : ℤ) * N - MobPlan.Delta a1 a2 b1 b2).toNat)‖ ≤ U) :
    ‖∑ n ∈ Ioc Y1 Y2,
      if K ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat)
      then Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * f (((a2 : ℤ) * (n : ℤ) + b2).toNat)
      else 0‖ ≤ R * ((a2 : ℝ) * U + 2 * E) := by
  classical
  rw [high_identity hAmp x κ θ c hx.le hc K hK]
  have hb : ∀ T ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K,
      ‖∑ n ∈ Ioc Y1 Y2,
        Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) *
          (f (((a2 : ℤ) * (n : ℤ) + b2).toNat) *
            (Amp.F (MobPlan.bands x κ θ c) T (((a2 : ℤ) * (n : ℤ) + b2).toNat) : ℂ))‖ ≤
        (a2 : ℝ) * U + 2 * E := by
    intro T hT
    have hcard : T.card = K := (mem_powersetCard.mp hT).2
    obtain ⟨⟨X, hX⟩, hcarrier⟩ := (hAmp.2.2.2.2 x κ θ c hx hκ hc).2.2.2 T
    obtain ⟨hXK, hdisj, hsub⟩ := hcarrier X hX
    apply one_selected_set hAmp hForms x κ θ c hx.le hc a1 a2 b1 b2 ha1 ha2
      Y1 Y2 hbase T X (by omega) hX hdisj ?_ f g hf hg U E hU (hbad T)
      (hbound T X hcard hX)
    intro i p hp
    exact hcop p (bandPrimes_mono x κ θ c T univ (subset_univ T) (hsub i hp))
  calc
    _ ≤ ∑ T ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K,
        ‖∑ n ∈ Ioc Y1 Y2,
          Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) *
            (f (((a2 : ℤ) * (n : ℤ) + b2).toNat) *
              (Amp.F (MobPlan.bands x κ θ c) T (((a2 : ℤ) * (n : ℤ) + b2).toNat) : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _T ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K,
        ((a2 : ℝ) * U + 2 * E) := sum_le_sum hb
    _ ≤ R * ((a2 : ℝ) * U + 2 * E) := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)

end MobRootLocal1029
