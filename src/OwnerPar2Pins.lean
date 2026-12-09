import Par2Defs

/-! Audit proofs of the pins of `Par2Defs` (Parity2). -/

namespace OwnerPar2Pins

open Finset

private theorem moebius_six : ArithmeticFunction.moebius 6 = 1 := by
  have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (m := 2) (n := 3) (by norm_num)
  norm_num [ArithmeticFunction.moebius_apply_prime] at h
  exact h

private theorem moebius_fifteen : ArithmeticFunction.moebius 15 = 1 := by
  have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (m := 3) (n := 5) (by norm_num)
  norm_num [ArithmeticFunction.moebius_apply_prime] at h
  exact h

private theorem moebius_four : ArithmeticFunction.moebius 4 = 0 := by
  change ArithmeticFunction.moebius (2 ^ 2) = 0
  rw [ArithmeticFunction.moebius_apply_prime_pow (by norm_num) (by norm_num)]
  norm_num

private theorem moebius_eight : ArithmeticFunction.moebius 8 = 0 := by
  change ArithmeticFunction.moebius (2 ^ 3) = 0
  rw [ArithmeticFunction.moebius_apply_prime_pow (by norm_num) (by norm_num)]
  norm_num

private theorem moebius_nine : ArithmeticFunction.moebius 9 = 0 := by
  change ArithmeticFunction.moebius (3 ^ 2) = 0
  rw [ArithmeticFunction.moebius_apply_prime_pow (by norm_num) (by norm_num)]
  norm_num

private theorem interval_twelve : Icc 1 12 =
    ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) := by decide

private theorem interval_fourteen : Icc 1 14 =
    ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ) := by decide

private theorem primes_twelve : (Icc 1 12).filter Nat.Prime = {2, 3, 5, 7, 11} := by
  norm_num [interval_twelve, Finset.filter_insert, Finset.filter_singleton]

private theorem primes_fourteen : (Icc 1 14).filter Nat.Prime = {2, 3, 5, 7, 11, 13} := by
  norm_num [interval_fourteen, Finset.filter_insert, Finset.filter_singleton]

private theorem floor_half : ⌊(25 / 2 : ℝ)⌋₊ = 12 := by
  apply (Nat.floor_eq_iff (by norm_num : (0 : ℝ) ≤ 25 / 2)).mpr
  norm_num

theorem roughPin : Par2.RoughPin := by
  classical
  unfold Par2.RoughPin Par2.atInt Par2.muRough Par2.Rough
  norm_num [Nat.primeFactors, moebius_six, moebius_fifteen, moebius_nine,
    ArithmeticFunction.moebius_apply_prime]

open Classical in
private theorem cnt_eq_filter (ε ν : ℤ) (Z x : ℝ) :
    Par2.cnt ε ν Z x = (((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter fun p : ℕ =>
      0 < (p : ℤ) + ν ∧ Par2.Rough Z ((p : ℤ) + ν).toNat ∧
        ArithmeticFunction.moebius ((p : ℤ) + ν).toNat = ε).card := by
  classical
  rw [Par2.cnt, Finset.filter_filter]

open Classical in
private theorem cntSq_eq_filter (ν : ℤ) (Z x : ℝ) :
    Par2.cntSq ν Z x = (((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter fun p : ℕ =>
      0 < (p : ℤ) + ν ∧ Par2.Rough Z ((p : ℤ) + ν).toNat ∧
        ArithmeticFunction.moebius ((p : ℤ) + ν).toNat ≠ 0).card := by
  classical
  rw [Par2.cntSq, Finset.filter_filter]

theorem cntPin : Par2.CntPin := by
  classical
  unfold Par2.CntPin
  simp only [cnt_eq_filter, cntSq_eq_filter, Nat.floor_ofNat, floor_half,
    primes_twelve, primes_fourteen]
  norm_num only [Finset.filter_insert, Finset.filter_singleton]
  unfold Par2.Rough
  norm_num [Finset.filter_insert, Finset.filter_singleton, Nat.primeFactors, moebius_four, moebius_eight,
    moebius_nine, moebius_fifteen, ArithmeticFunction.moebius_apply_prime]

theorem sumPin : Par2.SumPin := by
  classical
  unfold Par2.SumPin
  simp only [Nat.floor_ofNat, floor_half, primes_twelve, primes_fourteen]
  norm_num
  unfold Par2.atInt Par2.muRough Par2.Rough
  norm_num [Nat.primeFactors, moebius_four, moebius_nine, moebius_fifteen,
    ArithmeticFunction.moebius_apply_prime]

end OwnerPar2Pins
