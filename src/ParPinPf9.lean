import ParPins

namespace ParPinPf9

open ArithmeticFunction Finset

theorem primes30 : (Icc 1 30).filter Nat.Prime = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
  ext p
  simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    interval_cases p <;> first | decide | (exfalso; norm_num at hp)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

theorem mu_sq {p : ℕ} (hp : p.Prime) : moebius (p ^ 2) = 0 := by
  rw [moebius_apply_prime_pow hp (by norm_num)]
  norm_num

theorem mu_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : moebius (p * q) = 1 := by
  rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hpq),
    moebius_apply_prime hp, moebius_apply_prime hq]
  norm_num

theorem mu4 : moebius 4 = 0 := by simpa using mu_sq (p := 2) (by norm_num)
theorem mu9 : moebius 9 = 0 := by simpa using mu_sq (p := 3) (by norm_num)
theorem mu25 : moebius 25 = 0 := by simpa using mu_sq (p := 5) (by norm_num)
theorem mu15 : moebius 15 = 1 := by simpa using mu_pq (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num)
theorem mu21 : moebius 21 = 1 := by simpa using mu_pq (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num)
theorem mu5 : moebius 5 = -1 := moebius_apply_prime (by norm_num)
theorem mu7 : moebius 7 = -1 := moebius_apply_prime (by norm_num)
theorem mu13 : moebius 13 = -1 := moebius_apply_prime (by norm_num)
theorem mu19 : moebius 19 = -1 := moebius_apply_prime (by norm_num)
theorem mu31 : moebius 31 = -1 := moebius_apply_prime (by norm_num)

theorem sum_direct : (∑ p ∈ (Icc 1 30).filter Nat.Prime, Par.mu (p + 2)) = -3 := by
  rw [primes30]
  simp only [Par.mu]
  simp [Finset.sum_insert, mu4, mu5, mu7, mu9, mu13, mu15, mu19, mu21, mu25, mu31]
  norm_num

theorem sum_frozen :
    (∑ p ∈ (Icc 1 ⌊(30 : ℝ)⌋₊).filter Nat.Prime, Mob.atInt Par.mu ((p : ℤ) + 2)) = -3 := by
  have hfl : ⌊(30 : ℝ)⌋₊ = 30 := by norm_num
  rw [hfl, ← sum_direct]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  unfold Mob.atInt
  rw [ite_eq_left (by omega)]
  congr 1

theorem muSumPin : ParPins.MuSumPin := ⟨sum_direct, sum_frozen⟩

end ParPinPf9

