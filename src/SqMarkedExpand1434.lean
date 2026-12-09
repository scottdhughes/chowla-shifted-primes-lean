import SqMarkedFb1434

namespace SqMarked1434
open Finset Classical
set_option maxHeartbeats 800000

lemma expand (X : Dirty.Data) (hK : X.K = 1) (j0 : Fin X.K) (I : Finset ℕ)
    (pred : ℕ → Prop) [DecidablePred pred] (N : ℕ → ℕ) (ξ γ f : ℕ → ℂ) :
    (∑ n ∈ I.filter pred, TypeI.Fb X ξ γ (N n) * f (N n)) =
      ∑ a ∈ Dirty.P X j0, ξ a *
        ∑ n ∈ I.filter (fun (n : ℕ) => pred n ∧ a ∣ N n), γ (N n/a) * f (N n) := by
  simp only [fb_one X hK j0 ξ γ,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro n hn
  by_cases hp : pred n <;> by_cases hd : a ∣ N n <;> simp [hp,hd]
  ring

end SqMarked1434
