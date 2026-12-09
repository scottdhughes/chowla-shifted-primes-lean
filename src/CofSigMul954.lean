import CofPins

namespace CofSigMul954
open Finset

theorem sigMul : CofPins.SigMul := by
  intro ξ p q hp hq hpq
  unfold EngineEnd.sig
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    Finset.singleton_union, Finset.prod_insert (by simpa using hpq), Finset.prod_singleton]


end CofSigMul954
