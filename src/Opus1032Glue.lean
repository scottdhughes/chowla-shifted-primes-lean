import MobPlan


open scoped BigOperators
open Finset
namespace Opus1032Glue

lemma atInt_disc (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (z : ℤ) :
    ‖Mob.atInt f z‖ ≤ 1 := by
  unfold Mob.atInt
  split_ifs <;> simp_all

lemma gamR_disc (a q r : ℕ) (b : ℤ) (γ : ℕ → ℂ)
    (hγ : ∀ n, ‖γ n‖ ≤ 1) : ∀ h, ‖MobPlan.gamR a q b r γ h‖ ≤ 1 := by
  intro h
  unfold MobPlan.gamR
  split_ifs <;> simp_all

lemma sum_norm_bad {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (P : ι → Prop) [DecidablePred P] (u v : ι → ℂ)
    (heq : ∀ n ∈ I, P n → u n = v n)
    (hu : ∀ n ∈ I, ‖u n‖ ≤ 1) (hv : ∀ n ∈ I, ‖v n‖ ≤ 1) :
    ‖(∑ n ∈ I, u n) - ∑ n ∈ I, v n‖ ≤ 2 * ((I.filter (fun n => ¬ P n)).card : ℝ) := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ I, ‖u n - v n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ I, if P n then (0 : ℝ) else 2 := by
      apply sum_le_sum
      intro n hn
      split_ifs with hp
      · simp [heq n hn hp]
      · exact (norm_sub_le _ _).trans (by linarith [hu n hn, hv n hn])
    _ = _ := by
      have hite (n : ι) : (if P n then (0 : ℝ) else 2) = if ¬ P n then 2 else 0 := by
        by_cases hp : P n <;> simp [hp]
      calc
        _ = ∑ n ∈ I, if ¬ P n then (2 : ℝ) else 0 := sum_congr rfl (fun n hn => hite n)
        _ = ∑ _n ∈ I.filter (fun n => ¬ P n), (2 : ℝ) := (sum_filter _ _).symm
        _ = _ := by simp [mul_comm]

lemma finite_union_count {ι τ : Type*} [DecidableEq ι] [DecidableEq τ]
    (I : Finset ι) (J : Finset τ) (P : ι → Prop) [DecidablePred P]
    (Q : τ → ι → Prop) [∀ j, DecidablePred (Q j)]
    (hcover : ∀ n ∈ I, P n → ∃ j ∈ J, Q j n) :
    ((I.filter P).card : ℝ) ≤ ∑ j ∈ J, ((I.filter (Q j)).card : ℝ) := by
  have hsub : I.filter P ⊆ J.biUnion (fun j => I.filter (Q j)) := by
    intro n hn
    obtain ⟨j, hj, hq⟩ := hcover n (mem_filter.mp hn).1 (mem_filter.mp hn).2
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨(mem_filter.mp hn).1, hq⟩⟩
  exact_mod_cast (card_le_card hsub).trans (card_biUnion_le)

lemma coefficient_sum_bound {ι τ : Type*} (I : Finset ι) (J : Finset τ)
    (a : ι → τ → ℂ) (z : ι → τ → ℂ) (M H : ℝ)
    (hM : 0 ≤ M) (hmass : ∑ i ∈ I, ∑ j ∈ J, ‖a i j‖ ≤ M)
    (hH : 0 ≤ H) (hz : ∀ i ∈ I, ∀ j ∈ J, ‖z i j‖ ≤ H) :
    ‖∑ i ∈ I, ∑ j ∈ J, a i j * z i j‖ ≤ M * H := by
  calc
    _ ≤ ∑ i ∈ I, ‖∑ j ∈ J, a i j * z i j‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, ‖a i j‖ * H := by
      apply sum_le_sum
      intro i hi
      exact (norm_sum_le _ _).trans (sum_le_sum fun j hj => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hz i hi j hj) (norm_nonneg _))
    _ = (∑ i ∈ I, ∑ j ∈ J, ‖a i j‖) * H := by simp_rw [sum_mul]
    _ ≤ M * H := mul_le_mul_of_nonneg_right hmass hH

lemma integer_divisibility_of_toNat (p : ℕ) (z : ℤ) (hz : 0 ≤ z) :
    (p : ℤ) ∣ z ↔ p ∣ z.toNat := by
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hz]

lemma bandPrimes_mono (x κ θ c : ℝ)
    (W V : Finset (Fin (MobPlan.Nstar x κ θ c))) (h : W ⊆ V) :
    MobPlan.bandPrimes x κ θ c W ⊆ MobPlan.bandPrimes x κ θ c V :=
  by
    intro p hp
    obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i, h hi, hp⟩

/-- Exact high-marked identity; no analytic estimates. -/
lemma high_identity (hAmp : MobPlan.AmpBridge)
    (x κ θ c : ℝ) (hx : 1 ≤ x) (hc : 1 ≤ c) (K : ℕ) (hK : 1 ≤ K)
    (I : Finset ℕ) (N : ℕ → ℕ) (G f : ℕ → ℂ) :
    (∑ n ∈ I, if K ≤ Amp.varpi (MobPlan.bands x κ θ c) (N n)
      then G n * f (N n) else 0) =
    ∑ T ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K,
      ∑ n ∈ I, G n * (f (N n) * (Amp.F (MobPlan.bands x κ θ c) T (N n) : ℂ)) := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have he := congrArg (fun q : ℚ => (q : ℂ)) (hAmp.1 x κ θ c hx hc K hK (N n))
  push_cast at he
  rw [← mul_sum, ← mul_sum, ← he]
  split_ifs <;> simp [mul_assoc]

lemma xiPsi_disc {q : ℕ} (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (ψ : DirichletCharacter ℂ q) : ∀ p, ‖MobPlan.xiPsi f ψ p‖ ≤ 1 := by
  intro p
  rw [MobPlan.xiPsi, norm_mul]
  exact (mul_le_mul (hf p) (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (by ring)

end Opus1032Glue


open scoped BigOperators
open Finset
open Classical
namespace Opus1032Glue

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

end Opus1032Glue
