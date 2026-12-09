import MobPlan

namespace Opus1032

open Finset

theorem split_exchange {α β γ : Type*} (A : Finset α) (B : α → Finset β) (I : Finset γ)
    (F : α → β → γ → ℂ) :
    ∑ a ∈ A, ∑ b ∈ B a, ∑ n ∈ I, F a b n = ∑ n ∈ I, ∑ a ∈ A, ∑ b ∈ B a, F a b n := by
  calc ∑ a ∈ A, ∑ b ∈ B a, ∑ n ∈ I, F a b n = ∑ a ∈ A, ∑ n ∈ I, ∑ b ∈ B a, F a b n :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem split_gen {τ υ : Type*} (I : Finset ℕ) (L : Finset τ) (B : τ → Finset υ) (s : υ → ℂ)
    (X : ℕ → τ → υ → ℂ) (lhs A C : ℕ → ℂ)
    (h : ∀ n ∈ I, lhs n = A n + (∑ T ∈ L, ∑ U ∈ B T, s U * X n T U) + C n) :
    ∑ n ∈ I, lhs n =
      ∑ n ∈ I, A n + (∑ T ∈ L, ∑ U ∈ B T, s U * ∑ n ∈ I, X n T U) + ∑ n ∈ I, C n := by
  simp_rw [Finset.mul_sum]
  rw [split_exchange, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h

/-- The exact split S = S1 + S2 + S3 with the signed expansion of S2 (fixed statement; proof to be supplied). -/
theorem split_identity (hSplit : MobPlan.MarkedSplit) (x κ θ c : ℝ) (K1 K2 : ℕ)
    (a1 a2 : ℕ) (b1 b2 : ℤ) (I : Finset ℕ) (f g : ℕ → ℂ)
    (hpos : ∀ n ∈ I, 0 < (a1 : ℤ) * (n : ℤ) + b1 ∧ 0 < (a2 : ℤ) * (n : ℤ) + b2) :
    ∑ n ∈ I, Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2) =
      (∑ n ∈ I, if K1 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat)
        then Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * f (((a2 : ℤ) * (n : ℤ) + b2).toNat) else 0) +
      (∑ T' ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter (fun T' => T'.card < K1),
        ∑ U ∈ T'.powerset, ((-1 : ℂ) ^ U.card) *
          ∑ n ∈ I, if K2 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a1 : ℤ) * (n : ℤ) + b1).toNat)
            then Mob.atInt (MobPlan.gW f (MobPlan.PiW x κ θ c (U ∪ (univ \ T'))))
                ((a2 : ℤ) * (n : ℤ) + b2) * g (((a1 : ℤ) * (n : ℤ) + b1).toNat) else 0) +
      (∑ n ∈ I, if ¬ K1 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat) ∧
          ¬ K2 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a1 : ℤ) * (n : ℤ) + b1).toNat)
        then Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2) else 0) := by
  apply split_gen
  intro n hn
  obtain ⟨h1, h2⟩ := hpos n hn
  have hg : Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) = g (((a1 : ℤ) * (n : ℤ) + b1).toNat) := by
    simp [Mob.atInt, h1]
  have hf : Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2) = f (((a2 : ℤ) * (n : ℤ) + b2).toNat) := by
    simp [Mob.atInt, h2]
  have hgW : ∀ m, Mob.atInt (MobPlan.gW f m) ((a2 : ℤ) * (n : ℤ) + b2) =
      MobPlan.gW f m (((a2 : ℤ) * (n : ℤ) + b2).toNat) := by
    intro m; simp [Mob.atInt, h2]
  simp only [hg, hf, hgW]
  generalize (((a1 : ℤ) * (n : ℤ) + b1).toNat) = N1
  generalize (((a2 : ℤ) * (n : ℤ) + b2).toNat) = N2
  have he := congrArg (fun z : ℤ => (z : ℂ)) (hSplit.1 x κ θ c K1 N2)
  push_cast at he
  have hmid : (∑ T' ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
        (fun T' => T'.card < K1), ∑ U ∈ T'.powerset, ((-1 : ℂ) ^ U.card) *
          (if K2 ≤ Amp.varpi (MobPlan.bands x κ θ c) N1
            then MobPlan.gW f (MobPlan.PiW x κ θ c (U ∪ (univ \ T'))) N2 * g N1 else 0)) =
      (if K2 ≤ Amp.varpi (MobPlan.bands x κ θ c) N1 then f N2 * g N1 else 0) *
        ∑ T' ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
          (fun T' => T'.card < K1), ∑ U ∈ T'.powerset, ((-1 : ℂ) ^ U.card) *
            (if Nat.Coprime N2 (MobPlan.PiW x κ θ c (U ∪ (univ \ T'))) then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T' _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    unfold MobPlan.gW
    split_ifs <;> ring
  rw [hmid, ← he]
  by_cases hA : K1 ≤ Amp.varpi (MobPlan.bands x κ θ c) N2 <;>
    by_cases hB : K2 ≤ Amp.varpi (MobPlan.bands x κ θ c) N1 <;>
    simp [hA, hB, not_le.mp]
  all_goals ring

end Opus1032
