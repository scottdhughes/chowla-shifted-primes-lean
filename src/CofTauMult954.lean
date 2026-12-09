import CofPins

namespace CofTauMult954
open Finset

theorem tau3Mult : CofPins.Tau3Mult := by
  refine ⟨by simp, ?_⟩
  intro m n hmn
  rw [Nat.Coprime.card_divisors_mul hmn]
  push_cast
  ring


end CofTauMult954
