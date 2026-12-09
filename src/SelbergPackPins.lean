import SelbergPackStmt

/-! Proof of `SelbergPack.DefsPins` (Mobius). -/

namespace SelbergPackPins

open SelbergPack

theorem pins : SelbergPack.DefsPins := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs hP hw
    simp only [Sieve.siftedSum, hs, hP, hw]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h : (Finset.filter (fun d => Nat.Coprime 6 d) (Finset.Icc 1 6)).card = 2 := by decide
    rw [h]
    norm_num
  · intro s hs hw hX hnu
    have hm : s.multSum 2 = 3 := by
      simp only [Sieve.multSum, hs, hw]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h : (Finset.filter (fun n => 2 ∣ n) (Finset.Icc 1 6)).card = 3 := by decide
      rw [h]
      norm_num
    refine ⟨hm, ?_⟩
    simp only [Sieve.rem, hm, hX, hnu]
    norm_num
  · intro s hP hl hnu
    have h1 : s.nu 1 = 1 := s.nu_mult.map_one
    have hd : Nat.divisors 6 = {1, 2, 3, 6} := by decide
    have t1 : s.selbergTerms 1 = 1 := by
      simp [Sieve.selbergTerms, ArithmeticFunction.pmul_apply, h1]
    have t2 : s.selbergTerms 2 = 1 := by
      simp only [Sieve.selbergTerms, ArithmeticFunction.pmul_apply,
        ArithmeticFunction.prodPrimeFactors_apply (by norm_num : (2 : ℕ) ≠ 0),
        Nat.prime_two.primeFactors, Finset.prod_singleton, hnu]
      norm_num
    simp only [SelbergSieve.selbergBoundingSum, hP, hl, hd]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    norm_num [t1, t2]

end SelbergPackPins
