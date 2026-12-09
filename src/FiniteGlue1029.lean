import MobPlan

open scoped BigOperators
open Finset
namespace MobRootLocal1029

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

end MobRootLocal1029
