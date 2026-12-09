import OmegaSDDefs

/-! Audit proofs of the pins of `OmegaSDDefs` (OmegaSD). -/

namespace OwnerOmegaSDPins

open Finset OmegaSD

theorem dz_eq_prod {z : ℂ} {n : ℕ} (hn : n ≠ 0) :
    dz z n = n.factorization.prod fun _ k => dzPP z k := by
  simp [dz, hn, Finsupp.prod, Nat.support_factorization]

theorem dz_one_arg (z : ℂ) : dz z 1 = 1 := by simp [dz]

theorem dz_mul (z : ℂ) (m n : ℕ) (h : Nat.Coprime m n) : dz z (m * n) = dz z m * dz z n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [dz]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dz]
  rw [dz_eq_prod (Nat.mul_ne_zero hm hn), dz_eq_prod hm, dz_eq_prod hn,
    Nat.factorization_mul_of_coprime h]
  apply Finsupp.prod_add_index_of_disjoint
  simpa [Nat.support_factorization] using h.disjoint_primeFactors

theorem dz_prime_pow (z : ℂ) {p j : ℕ} (hp : p.Prime) (_hj : j ≠ 0) : dz z (p ^ j) = dzPP z j := by
  rw [dz_eq_prod (pow_ne_zero j hp.ne_zero), hp.factorization_pow, Finsupp.prod_single_index]
  simp [dzPP]

theorem dzPP_one (j : ℕ) : dzPP 1 j = 1 := by
  rw [dzPP, ascPochhammer_eval_one]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))

theorem dzPP_zero (j : ℕ) : dzPP 0 j = if j = 0 then 1 else 0 := by
  rw [dzPP, ascPochhammer_eval_zero]
  split_ifs with h
  · subst h; simp
  · simp

theorem asc_two (j : ℕ) : (ascPochhammer ℂ j).eval 2 = ((j + 1).factorial : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    rw [Nat.factorial_succ (j + 1)]
    push_cast
    ring

theorem dzPP_two (j : ℕ) : dzPP 2 j = ((j + 1 : ℕ) : ℂ) := by
  have h : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [dzPP, asc_two, Nat.factorial_succ]
  push_cast
  rw [mul_div_assoc, div_self h, mul_one]

theorem dzPP_neg_one (j : ℕ) : dzPP (-1) j = if j = 0 then 1 else if j = 1 then -1 else 0 := by
  rcases j with _ | j
  · simp [dzPP]
  · rw [dzPP, ascPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one, neg_add_cancel, ascPochhammer_eval_zero]
    rcases j with _ | j
    · simp
    · simp

theorem dzPin : DzPin := by
  refine ⟨?_, ?_, ?_, ?_, ?_, dz_mul⟩
  · intro n hn
    rw [dz_eq_prod (by omega)]
    simp [Finsupp.prod, dzPP_one]
  · intro n hn
    rw [dz_eq_prod (by omega)]
    split_ifs with h1
    · subst h1; simp [Finsupp.prod]
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      have hmem : p ∈ n.factorization.support := by
        rw [Nat.support_factorization]
        exact Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
      apply Finset.prod_eq_zero hmem
      show dzPP 0 (n.factorization p) = 0
      rw [dzPP_zero, if_neg]
      exact Finsupp.mem_support_iff.mp hmem
  · intro n hn
    rw [dz_eq_prod (by omega), Nat.card_divisors (by omega)]
    simp only [Finsupp.prod, Nat.support_factorization, dzPP_two]
    push_cast
    rfl
  · intro n hn
    rw [dz_eq_prod (by omega),
      ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
        ArithmeticFunction.isMultiplicative_moebius (by omega)]
    simp only [Finsupp.prod, Nat.support_factorization]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hk : n.factorization p ≠ 0 := by
      have := Nat.support_factorization n ▸ hp
      exact Finsupp.mem_support_iff.mp this
    rw [ArithmeticFunction.moebius_apply_prime_pow hpp hk, dzPP_neg_one, if_neg hk]
    split_ifs <;> simp
  · intro z p hp
    refine ⟨?_, ?_, ?_⟩
    · have := dz_prime_pow z hp (j := 1) one_ne_zero
      rw [pow_one] at this
      rw [this]
      simp [dzPP]
    · rw [dz_prime_pow z hp (by norm_num)]
      simp [dzPP, ascPochhammer_succ_right, Nat.factorial]
    · rw [dz_prime_pow z hp (by norm_num)]
      simp [dzPP, ascPochhammer_succ_right, Nat.factorial]

private theorem floor_nine_half : ⌊(9 / 2 : ℝ)⌋₊ = 4 := by
  apply (Nat.floor_eq_iff (by norm_num : (0 : ℝ) ≤ 9 / 2)).mpr
  norm_num

private theorem icc2 : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
private theorem icc3 : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
private theorem icc4 : Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
private theorem icc5 : Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide

private theorem oddp2 : (Icc 1 2).filter (fun p : ℕ => p.Prime ∧ 2 < p) = ∅ := by
  rw [icc2]; decide
private theorem oddp3 : (Icc 1 3).filter (fun p : ℕ => p.Prime ∧ 2 < p) = {3} := by
  rw [icc3]; decide
private theorem oddp4 : (Icc 1 4).filter (fun p : ℕ => p.Prime ∧ 2 < p) = {3} := by
  rw [icc4]; decide
private theorem oddp5 : (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ 2 < p) = {3, 5} := by
  rw [icc5]; decide

private theorem pf15 : Nat.primeFactors 15 = {3, 5} := by simp [Nat.primeFactors]
private theorem pf9 : Nat.primeFactors 9 = {3} := by simp [Nat.primeFactors]
private theorem pf21 : Nat.primeFactors 21 = {3, 7} := by simp [Nat.primeFactors]
private theorem pf25 : Nat.primeFactors 25 = {5} := by simp [Nat.primeFactors]
private theorem pf8 : Nat.primeFactors 8 = {2} := by simp [Nat.primeFactors]

theorem hwPin : HwPin := by
  unfold HwPin hw PiW
  simp only [Nat.floor_ofNat, floor_nine_half, oddp2, oddp3, oddp4, oddp5, pf15, pf9, pf21, pf25, pf8]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

theorem gw_one (w : ℝ) : Gw w 1 = 1 := by
  unfold Gw
  rw [sub_self, Real.rpow_zero, one_mul]
  apply Finset.prod_eq_one
  intro q hq
  have h2 : (2 : ℝ) < q := by exact_mod_cast (Finset.mem_filter.mp hq).2.2
  have hne : (1 - 1 / (q : ℝ)) ≠ 0 := by
    have : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  unfold gfac
  rw [Real.rpow_one, sub_self, zero_div, sub_zero, mul_one]
  exact inv_mul_cancel₀ hne

theorem gw_zero (w : ℝ) : Gw w 0 = PiW w := by
  unfold Gw PiW gfac
  simp

theorem gw_five_two : Gw 5 2 = 17 / 18 := by
  unfold Gw gfac
  rw [Nat.floor_ofNat, oddp5, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    Finset.prod_pair (by norm_num)]
  simp only [Real.rpow_two]
  norm_num

theorem gw_three_two : Gw 3 2 = 5 / 6 := by
  unfold Gw gfac
  rw [Nat.floor_ofNat, oddp3, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    Finset.prod_singleton]
  simp only [Real.rpow_two]
  norm_num

theorem gwPin : GwPin := ⟨gw_one, gw_zero, gw_five_two, gw_three_two⟩

private theorem sumSet : (Icc 1 25).filter
    (fun N : ℕ => Odd N ∧ ArithmeticFunction.cardFactors N = 2) = {9, 15, 21, 25} := by
  ext N
  simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, ho, hk⟩
    interval_cases N <;> simp_all [ArithmeticFunction.cardFactors_apply, Nat.odd_iff]
  · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, by decide, ?_⟩ <;>
      simp [ArithmeticFunction.cardFactors_apply]

theorem sumPin : SumPin := by
  unfold SumPin
  obtain ⟨h15, -, h9, h21, h25, -⟩ := hwPin
  rw [Nat.floor_ofNat, sumSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), h9, h15, h21, h25]
  norm_num

end OwnerOmegaSDPins
