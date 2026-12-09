import WRootWMarked1234
import Endpoints1029

/-! Draft: the per-range split of the MainWMob root (the analogue of the `hsum` step of
`MobRootLocal1029.root`, Root1029). For `n ∈ (Y1, Y2]` with `N2 = a2 n + b2 > 0`, the term
`t(n) = g(N1) f(N2)` splits into the part with at least `K` marked bands (bounded by `high_marked_bound_W`) and the
rest (bounded by `low_marked_bound_W` with the weight `F`, `|f| ≤ F`). The analytic inputs `U` (from
`WPlan.MarkedTermW`), `E` (from `WPlan.TwiceDiv`), `V` (from `WPlan.UnmarkedW` and `WPlan.DensityBands`) and the
counts `R` (from `MobPlan.BandProduct`, `MobPlan.MarkedSplit` (c)) are hypotheses here. -/

open scoped BigOperators
open Finset
open Classical

namespace WRootW1234

theorem local_split_W
    (hAmp : MobPlan.AmpBridge) (hAmpW : WPlan.AmpW) (hForms : MobPlan.FormsReduction)
    (hCoeff : WPlan.CoeffBounds) (hSplit : MobPlan.MarkedSplit)
    (x κ θ c : ℝ) (hx : 1 < x) (hκ : 0 < κ) (hc : 1 ≤ c)
    (a1 a2 : ℕ) (b1 b2 : ℤ) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (Y1 Y2 K : ℕ) (hK : 1 ≤ K) (hbase : 0 ≤ (a2 : ℤ) * (Y1 : ℤ) + b2)
    (hcop : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ, ¬ p ∣ a2)
    (C : ℕ) (hC : 1 ≤ C) (F : ℕ → ℝ) (hF0 : ∀ n, 0 ≤ F n)
    (hFC : ∀ n : ℕ, 1 ≤ n → F n ≤ (TypeI.tau C n : ℝ))
    (f g : ℕ → ℂ) (hf : Weighted.MultC f) (hfF : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ F n) (hg : ∀ n, ‖g n‖ ≤ 1)
    (U E V R : ℝ) (hU : 0 ≤ U) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hcountHi : (((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K).card : ℝ) ≤ R)
    (hcountLo : ((((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
      (fun T' => T'.card < K)).card) : ℝ) ≤ R)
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
            (((MobPlan.dil a2 a1 : ℤ) * N - MobPlan.Delta a1 a2 b1 b2).toNat)‖ ≤ U)
    (hone : ∀ T' : Finset (Fin (MobPlan.Nstar x κ θ c)), T'.card < K →
      ∑ n ∈ Ioc Y1 Y2, Trunc.atR (fun m : ℕ =>
          if Nat.Coprime m (∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), p) then F m else 0)
        ((a2 : ℤ) * (n : ℤ) + b2) ≤ V) :
    ‖∑ n ∈ Ioc Y1 Y2, Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)‖ ≤
      R * ((a2 : ℝ) * U + (1 + (C : ℝ) ^ K) * E) + R * V := by
  classical
  let t (n : ℕ) : ℂ := Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)
  have hfb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ) := fun n hn => (hfF n hn).trans (hFC n hn)
  have hhigh := high_marked_bound_W hAmp hAmpW hForms hCoeff x κ θ c hx hκ hc a1 a2 b1 b2 ha1 ha2
    Y1 Y2 K hK hbase hcop C hC f g hf hfb hg U E R hU hE hcountHi hbad hbound
  have ht : ∀ n ∈ Ioc Y1 Y2, ‖t n‖ ≤ F (((a2 : ℤ) * (n : ℤ) + b2).toNat) := by
    intro n hn
    have hpos := MobRootLocal1029.affine_positive a2 b2 Y1 n ha2 hbase (mem_Ioc.mp hn).1
    have hN1 : 1 ≤ ((a2 : ℤ) * (n : ℤ) + b2).toNat := by omega
    have hat : Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2) = f (((a2 : ℤ) * (n : ℤ) + b2).toNat) := by
      simp only [Mob.atInt, if_pos hpos]
    dsimp only [t]
    rw [norm_mul, hat]
    calc ‖Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1)‖ * ‖f (((a2 : ℤ) * (n : ℤ) + b2).toNat)‖
        ≤ 1 * F (((a2 : ℤ) * (n : ℤ) + b2).toNat) :=
          mul_le_mul (MobRootLocal1029.atInt_disc g hg _) (hfF _ hN1) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hlow := low_marked_bound_W hSplit x κ θ c a2 b2 Y1 Y2 K hbase ha2 F hF0 t ht V R hV hone hcountLo
  have hsum : (∑ n ∈ Ioc Y1 Y2, t n) =
      (∑ n ∈ Ioc Y1 Y2,
        if K ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat)
        then Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * f (((a2 : ℤ) * (n : ℤ) + b2).toNat)
        else 0) +
      (∑ n ∈ Ioc Y1 Y2,
        if Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat) < K
        then t n else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have hpos := MobRootLocal1029.affine_positive a2 b2 Y1 n ha2 hbase (mem_Ioc.mp hn).1
    have hat : Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2) = f (((a2 : ℤ) * (n : ℤ) + b2).toNat) := by
      simp only [Mob.atInt, if_pos hpos]
    by_cases hh : K ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat)
    · simp [hh, not_lt.mpr hh, t, hat]
    · simp [hh, Nat.lt_of_not_ge hh]
  change ‖∑ n ∈ Ioc Y1 Y2, t n‖ ≤ _
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add hhigh hlow)

end WRootW1234
