import WeightedPlan
import TruncPinsPf1211

namespace Sol1247DC
open Finset

theorem tau_mult (C m n : ℕ) (h : Nat.Coprime m n) :
    TypeI.tau C (m*n) = TypeI.tau C m * TypeI.tau C n := by
  exact (ArithmeticFunction.isMultiplicative_zeta.pow (k := C)).map_mul_of_coprime h

theorem tau_prime (C p : ℕ) (hp : p.Prime) : TypeI.tau C p = C := by
  induction C with
  | zero => simp [TypeI.tau, hp.ne_one]
  | succ C ih =>
    rw [TruncPinsPf1211.tau_succ, hp.divisors]
    simp [Ne.symm hp.ne_one, TruncPinsPf1211.tau_at_one, ih, Nat.add_comm]

theorem tau_mono (C m n : ℕ) (hC : 1 ≤ C) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    TypeI.tau C m ≤ TypeI.tau C (m*n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C ≠ 0)
  rw [TruncPinsPf1211.tau_succ, TruncPinsPf1211.tau_succ]
  apply sum_le_sum_of_subset
  intro d hd
  apply Nat.mem_divisors.mpr
  exact ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp hd).1 n, by positivity⟩

theorem tau_prime_prod (C : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    TypeI.tau C (∏ p ∈ s, p) = C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TruncPinsPf1211.tau_at_one]
  | @insert p s hp ih =>
    have hpp : p.Prime := hs p (mem_insert_self p s)
    have hss : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hco : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact hpp.coprime_iff_not_dvd.mpr (by
        intro hdiv
        have heq : p = q := (Nat.dvd_prime (hss q hq)).mp hdiv |>.resolve_left hpp.ne_one
        exact hp (heq ▸ hq))
    rw [prod_insert hp, tau_mult C p _ hco, tau_prime C p hpp,
      ih hss, card_insert_of_notMem hp, pow_succ]
    exact Nat.mul_comm _ _

end Sol1247DC
