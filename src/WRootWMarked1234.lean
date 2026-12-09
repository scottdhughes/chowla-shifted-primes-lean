import WeightedPlan
import FiniteGlue1029

/-! Draft: the weighted `one_selected_set` of the MainWMob root (generalises
`MobRootLocal1029.one_selected_set`, MarkedFinite1029). For one set `T`: the exact identity on the `n` without a
squared band prime (`WPlan.AmpW` (a)), the difference bound `(1 + C^{|T|}) d_C(N)` on the others (`WPlan.AmpW` (b))
summed against the `d_C` mass of the exceptional `n` (the quantity of `WPlan.TwiceDiv`), and the forms reduction
applied to `f 1_{prime}` (same `sig`, `WPlan.CoeffBounds` (i)), so that the marked bound `U` is the one
`WPlan.MarkedTermW` gives. -/

open scoped BigOperators
open Finset
open Classical

namespace WRootW1234

theorem one_selected_set_W
    (hAmpW : WPlan.AmpW) (hForms : MobPlan.FormsReduction) (hCoeff : WPlan.CoeffBounds)
    (x κ θ c : ℝ) (hx : 1 ≤ x) (hc : 1 ≤ c)
    (a1 a2 : ℕ) (b1 b2 : ℤ) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (Y1 Y2 : ℕ) (hbase : 0 ≤ (a2 : ℤ) * (Y1 : ℤ) + b2)
    (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data)
    (hT : 1 ≤ T.card) (hX : MobPlan.TData x κ θ c T X)
    (hdisj : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j))
    (hcop : ∀ i : Fin X.K, ∀ p ∈ Dirty.P X i, ¬ p ∣ a2)
    (C : ℕ) (hC : 1 ≤ C) (f g : ℕ → ℂ) (hf : Weighted.MultC f)
    (hfb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ)) (hg : ∀ n, ‖g n‖ ≤ 1)
    (U E : ℝ) (hU : 0 ≤ U)
    (hbad : ∑ n ∈ (Ioc Y1 Y2).filter (fun n : ℕ =>
      ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((a2 : ℤ) * (n : ℤ) + b2).toNat)),
        (TypeI.tau C (((a2 : ℤ) * (n : ℤ) + b2).toNat) : ℝ) ≤ E)
    (hbound : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ a2),
      ‖∑ N ∈ Ioc ((a1 : ℤ) * (Y1 : ℤ) + b1) ((a1 : ℤ) * (Y2 : ℤ) + b1),
        Mob.atInt g N *
          TypeI.Fb X (EngineEnd.sig (MobPlan.xiPsi (fun p : ℕ => if p.Prime then f p else 0) ψ))
            (MobPlan.gamR (MobPlan.dil a1 a2) a2 b2 r (MobPlan.gamT x κ θ c T f))
            (((MobPlan.dil a2 a1 : ℤ) * N - MobPlan.Delta a1 a2 b1 b2).toNat)‖ ≤ U) :
    ‖∑ n ∈ Ioc Y1 Y2,
      Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) *
        (f (((a2 : ℤ) * (n : ℤ) + b2).toNat) *
          (Amp.F (MobPlan.bands x κ θ c) T (((a2 : ℤ) * (n : ℤ) + b2).toNat) : ℂ))‖ ≤
      (a2 : ℝ) * U + (1 + (C : ℝ) ^ T.card) * E := by
  classical
  set f' : ℕ → ℂ := fun p : ℕ => if p.Prime then f p else 0 with hf'
  let N (n : ℕ) := ((a2 : ℤ) * (n : ℤ) + b2).toNat
  let G (n : ℕ) := Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1)
  let γ := MobPlan.gamT x κ θ c T f
  let u (n : ℕ) := G n * (f (N n) * (Amp.F (MobPlan.bands x κ θ c) T (N n) : ℂ))
  let v (n : ℕ) := G n * TypeI.Fb X (EngineEnd.sig f) γ (N n)
  have hNpos : ∀ n ∈ Ioc Y1 Y2, 1 ≤ N n := by
    intro n hn
    have hn' : (Y1 : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast (mem_Ioc.mp hn).1
    have ha2' : (1 : ℤ) ≤ (a2 : ℤ) := by exact_mod_cast ha2
    have hpos : 1 ≤ (a2 : ℤ) * (n : ℤ) + b2 := by nlinarith
    show 1 ≤ ((a2 : ℤ) * (n : ℤ) + b2).toNat
    omega
  have hG : ∀ n, ‖G n‖ ≤ 1 := fun n => MobRootLocal1029.atInt_disc g hg _
  have hK : 0 ≤ 1 + (C : ℝ) ^ T.card := by positivity
  have hdiff : ‖(∑ n ∈ Ioc Y1 Y2, u n) - ∑ n ∈ Ioc Y1 Y2, v n‖ ≤ (1 + (C : ℝ) ^ T.card) * E := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ n ∈ Ioc Y1 Y2, ‖u n - v n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Ioc Y1 Y2,
            if Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (N n)
            then (0 : ℝ) else (1 + (C : ℝ) ^ T.card) * (TypeI.tau C (N n) : ℝ) := by
          apply sum_le_sum
          intro n hn
          by_cases hb : Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (N n)
          · rw [if_pos hb]
            have h1 := hAmpW.1 x κ θ c hx hc T X hT hX f hf (N n) hb
            have : u n = v n := by
              simp only [u, v]
              rw [h1]
            rw [this, sub_self, norm_zero]
          · rw [if_neg hb]
            have he : u n - v n = G n * (f (N n) * (Amp.F (MobPlan.bands x κ θ c) T (N n) : ℂ) -
                TypeI.Fb X (EngineEnd.sig f) γ (N n)) := by
              simp only [u, v]
              ring
            rw [he, norm_mul]
            have h2 := hAmpW.2.1 x κ θ c hx hc T X hT hX C f hC hfb (N n) (hNpos n hn)
            calc ‖G n‖ * ‖f (N n) * (Amp.F (MobPlan.bands x κ θ c) T (N n) : ℂ) -
                  TypeI.Fb X (EngineEnd.sig f) γ (N n)‖
                ≤ 1 * ((1 + (C : ℝ) ^ T.card) * (TypeI.tau C (N n) : ℝ)) :=
                  mul_le_mul (hG n) h2 (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
      _ = (1 + (C : ℝ) ^ T.card) * ∑ n ∈ (Ioc Y1 Y2).filter (fun n : ℕ =>
            ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (N n)), (TypeI.tau C (N n) : ℝ) := by
          rw [mul_sum, sum_filter]
          apply sum_congr rfl
          intro n _
          by_cases hb : Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (N n)
          · simp [hb]
          · simp [hb]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbad hK
  have hv : ‖∑ n ∈ Ioc Y1 Y2, v n‖ ≤ (a2 : ℝ) * U := by
    have hsig : EngineEnd.sig f = EngineEnd.sig f' := (hCoeff.1 f).symm
    change ‖∑ n ∈ Ioc Y1 Y2, Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) *
      TypeI.Fb X (EngineEnd.sig f) γ (((a2 : ℤ) * (n : ℤ) + b2).toNat)‖ ≤ _
    rw [hsig, (hForms a1 a2 b1 b2 ha1 ha2).2 X hdisj hcop f' γ g Y1 Y2 hbase]
    exact MobRootLocal1029.coefficient_sum_bound _ univ _ _ (a2 : ℝ) U (by positivity)
      (hForms a1 a2 b1 b2 ha1 ha2).1 hU (fun r _ ψ _ => hbound r ψ)
  have heq : (∑ n ∈ Ioc Y1 Y2, u n) =
      ((∑ n ∈ Ioc Y1 Y2, u n) - ∑ n ∈ Ioc Y1 Y2, v n) + ∑ n ∈ Ioc Y1 Y2, v n := by abel
  change ‖∑ n ∈ Ioc Y1 Y2, u n‖ ≤ _
  rw [heq]
  exact (norm_add_le _ _).trans (by linarith)

/-- Summation of `one_selected_set_W` over the `K`-sets (generalises `MobRootLocal1029.high_marked_bound`). -/
theorem high_marked_bound_W
    (hAmp : MobPlan.AmpBridge) (hAmpW : WPlan.AmpW) (hForms : MobPlan.FormsReduction)
    (hCoeff : WPlan.CoeffBounds)
    (x κ θ c : ℝ) (hx : 1 < x) (hκ : 0 < κ) (hc : 1 ≤ c)
    (a1 a2 : ℕ) (b1 b2 : ℤ) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (Y1 Y2 K : ℕ) (hK : 1 ≤ K) (hbase : 0 ≤ (a2 : ℤ) * (Y1 : ℤ) + b2)
    (hcop : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ, ¬ p ∣ a2)
    (C : ℕ) (hC : 1 ≤ C) (f g : ℕ → ℂ) (hf : Weighted.MultC f)
    (hfb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ)) (hg : ∀ n, ‖g n‖ ≤ 1)
    (U E R : ℝ) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hcount : (((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K).card : ℝ) ≤ R)
    (hbad : ∀ T : Finset (Fin (MobPlan.Nstar x κ θ c)),
      ∑ n ∈ (Ioc Y1 Y2).filter (fun n : ℕ =>
        ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((a2 : ℤ) * (n : ℤ) + b2).toNat)),
          (TypeI.tau C (((a2 : ℤ) * (n : ℤ) + b2).toNat) : ℝ) ≤ E)
    (hbound : ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data),
      T.card = K → MobPlan.TData x κ θ c T X →
      ∀ (r : ℕ) (ψ : DirichletCharacter ℂ a2),
      ‖∑ N ∈ Ioc ((a1 : ℤ) * (Y1 : ℤ) + b1) ((a1 : ℤ) * (Y2 : ℤ) + b1),
        Mob.atInt g N *
          TypeI.Fb X (EngineEnd.sig (MobPlan.xiPsi (fun p : ℕ => if p.Prime then f p else 0) ψ))
            (MobPlan.gamR (MobPlan.dil a1 a2) a2 b2 r (MobPlan.gamT x κ θ c T f))
            (((MobPlan.dil a2 a1 : ℤ) * N - MobPlan.Delta a1 a2 b1 b2).toNat)‖ ≤ U) :
    ‖∑ n ∈ Ioc Y1 Y2,
      if K ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat)
      then Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * f (((a2 : ℤ) * (n : ℤ) + b2).toNat)
      else 0‖ ≤ R * ((a2 : ℝ) * U + (1 + (C : ℝ) ^ K) * E) := by
  classical
  rw [MobRootLocal1029.high_identity hAmp x κ θ c hx.le hc K hK]
  have hb : ∀ T ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K,
      ‖∑ n ∈ Ioc Y1 Y2,
        Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) *
          (f (((a2 : ℤ) * (n : ℤ) + b2).toNat) *
            (Amp.F (MobPlan.bands x κ θ c) T (((a2 : ℤ) * (n : ℤ) + b2).toNat) : ℂ))‖ ≤
        (a2 : ℝ) * U + (1 + (C : ℝ) ^ K) * E := by
    intro T hT
    have hcard : T.card = K := (mem_powersetCard.mp hT).2
    obtain ⟨⟨X, hX⟩, hcarrier⟩ := (hAmp.2.2.2.2 x κ θ c hx hκ hc).2.2.2 T
    obtain ⟨_, hdisj, hsub⟩ := hcarrier X hX
    have h := one_selected_set_W hAmpW hForms hCoeff x κ θ c hx.le hc a1 a2 b1 b2 ha1 ha2
      Y1 Y2 hbase T X (by omega) hX hdisj ?_ C hC f g hf hfb hg U E hU (hbad T)
      (hbound T X hcard hX)
    · rw [hcard] at h
      exact h
    · intro i p hp
      exact hcop p (MobRootLocal1029.bandPrimes_mono x κ θ c T univ (subset_univ T) (hsub i hp))
  calc
    _ ≤ ∑ T ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K,
        ‖∑ n ∈ Ioc Y1 Y2,
          Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) *
            (f (((a2 : ℤ) * (n : ℤ) + b2).toNat) *
              (Amp.F (MobPlan.bands x κ θ c) T (((a2 : ℤ) * (n : ℤ) + b2).toNat) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _T ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K,
        ((a2 : ℝ) * U + (1 + (C : ℝ) ^ K) * E) := sum_le_sum hb
    _ ≤ R * ((a2 : ℝ) * U + (1 + (C : ℝ) ^ K) * E) := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)

/-- The unmarked integers (step (6)), by a union bound with the NONNEGATIVE weight `F` (replaces the cardinality
bound of `MobRootLocal1029.low_marked_bound`): if `|t(n)| ≤ F(a n + b)` and, for every set `T'` of fewer than `K`
bands, the masked sum `∑_n F 1_{(·, Π_{bands ∉ T'}) = 1}(a n + b)` is at most `V`, then the `n` with fewer than
`K` marked bands carry at most `R V`. -/
theorem low_marked_bound_W (hSplit : MobPlan.MarkedSplit)
    (x κ θ c : ℝ) (a : ℕ) (b : ℤ) (Y1 Y2 K : ℕ) (hbase : 0 ≤ (a : ℤ) * (Y1 : ℤ) + b) (ha : 1 ≤ a)
    (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) (t : ℕ → ℂ)
    (ht : ∀ n ∈ Ioc Y1 Y2, ‖t n‖ ≤ F (((a : ℤ) * (n : ℤ) + b).toNat)) (V R : ℝ) (hV : 0 ≤ V)
    (hone : ∀ T' : Finset (Fin (MobPlan.Nstar x κ θ c)), T'.card < K →
      ∑ n ∈ Ioc Y1 Y2, Trunc.atR (fun m : ℕ =>
          if Nat.Coprime m (∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), p) then F m else 0)
        ((a : ℤ) * (n : ℤ) + b) ≤ V)
    (hcount : ((((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
      (fun T' => T'.card < K)).card) : ℝ) ≤ R) :
    ‖∑ n ∈ Ioc Y1 Y2,
      if Amp.varpi (MobPlan.bands x κ θ c) (((a : ℤ) * (n : ℤ) + b).toNat) < K
      then t n else 0‖ ≤ R * V := by
  classical
  let J := (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter (fun T' => T'.card < K)
  let N (n : ℕ) := ((a : ℤ) * (n : ℤ) + b).toNat
  let FW (T' : Finset (Fin (MobPlan.Nstar x κ θ c))) : ℕ → ℝ := fun m : ℕ =>
    if Nat.Coprime m (∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), p) then F m else 0
  have hpos : ∀ n ∈ Ioc Y1 Y2, 0 < (a : ℤ) * (n : ℤ) + b := by
    intro n hn
    have hn' : (Y1 : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast (mem_Ioc.mp hn).1
    have ha' : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    nlinarith
  have hFW : ∀ T' n, 0 ≤ Trunc.atR (FW T') ((a : ℤ) * (n : ℤ) + b) := by
    intro T' n
    unfold Trunc.atR
    split_ifs
    · dsimp only [FW]
      split_ifs
      · exact hF _
      · exact le_refl _
    · exact le_refl _
  have hcover : ∀ n ∈ Ioc Y1 Y2, Amp.varpi (MobPlan.bands x κ θ c) (N n) < K →
      F (N n) ≤ ∑ T' ∈ J, Trunc.atR (FW T') ((a : ℤ) * (n : ℤ) + b) := by
    intro n hn hP
    obtain ⟨T', hT', hno⟩ := hSplit.2.1 x κ θ c K (N n) hP
    have hT'J : T' ∈ J := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hT'⟩
    have hcopr : Nat.Coprime (N n) (∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hprime : p.Prime := by
        obtain ⟨i, _, hpi⟩ := mem_biUnion.mp hp
        exact (mem_filter.mp hpi).2.1
      exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hprime).mpr (hno p hp))
    have hval : Trunc.atR (FW T') ((a : ℤ) * (n : ℤ) + b) = F (N n) := by
      unfold Trunc.atR
      rw [if_pos (hpos n hn)]
      dsimp only [FW]
      rw [if_pos hcopr]
    rw [← hval]
    exact single_le_sum (fun T'' _ => hFW T'' n) hT'J
  calc
    _ ≤ ∑ n ∈ Ioc Y1 Y2, ‖if Amp.varpi (MobPlan.bands x κ θ c) (N n) < K then t n else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc Y1 Y2, ∑ T' ∈ J, Trunc.atR (FW T') ((a : ℤ) * (n : ℤ) + b) := by
        apply sum_le_sum
        intro n hn
        by_cases hP : Amp.varpi (MobPlan.bands x κ θ c) (N n) < K
        · rw [if_pos hP]
          exact (ht n hn).trans (hcover n hn hP)
        · rw [if_neg hP, norm_zero]
          exact sum_nonneg (fun T' _ => hFW T' n)
    _ = ∑ T' ∈ J, ∑ n ∈ Ioc Y1 Y2, Trunc.atR (FW T') ((a : ℤ) * (n : ℤ) + b) := sum_comm
    _ ≤ ∑ _T' ∈ J, V := by
        apply sum_le_sum
        intro T' hT'
        exact hone T' (mem_filter.mp hT').2
    _ = (J.card : ℝ) * V := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ R * V := mul_le_mul_of_nonneg_right hcount hV

end WRootW1234
