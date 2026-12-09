import ParPlan

/-!
# `ParPlan.MertensRecip` (node n46), proved directly from Mathlib, with no hypotheses

For natural `n` put `S n = ∑_{p ≤ n} 1/p` and `A n = ∑_{p ≤ n} log p / p` (p prime).

1. `A n ≤ log n + log 4` for `n ≥ 1`. Legendre gives `v_p(n!) ≥ n/p - 1`, so
 `n A n - θ n ≤ log n! ≤ n log n`, and `θ n ≤ n log 4` (`Chebyshev.theta_le_log4_mul_x`).
2. Discrete partial summation, by induction on `N ≥ 2`, with `K = log 4`:
 `S N - A N / log N ≤ (log log N - log log 2) + K (1/log 2 - 1/log N)`.
 Base `N = 2`: both sides are `0`. Step: `S (N+1) - A (N+1) / log (N+1) = S N - A N / log (N+1)`,
 and `A N (1/log N - 1/log (N+1)) ≤ (log N + K)(1/log N - 1/log (N+1))`, where
 `1 - log N / log (N+1) ≤ log log (N+1) - log log N` (`1 - 1/z ≤ log z`).
3. So `S N ≤ log log N + (1 + K / log 2 - log log 2)`; for real `y ≥ 2` take `N = ⌊y⌋₊ ≥ 2`,
 for which `log log N ≤ log log y`.
-/

namespace Recip1184

open Finset

/-- `∑_{p ≤ n, p prime} 1/p`. -/
noncomputable def S (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), if k.Prime then (1 : ℝ) / (k : ℝ) else 0

/-- `∑_{p ≤ n, p prime} log p / p`. -/
noncomputable def A (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0

lemma S_succ (m : ℕ) :
    S (m + 1) = S m + (if (m + 1).Prime then (1 : ℝ) / ((m : ℝ) + 1) else 0) := by
  have h := Finset.sum_range_succ (fun k : ℕ => if k.Prime then (1 : ℝ) / (k : ℝ) else 0) (m + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact h

lemma A_succ (m : ℕ) :
    A (m + 1) = A m +
      (if (m + 1).Prime then Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1) else 0) := by
  have h := Finset.sum_range_succ
    (fun k : ℕ => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0) (m + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact h

lemma S_two : S 2 = 1 / 2 := by
  simp [S, Finset.sum_range_succ, Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two]

lemma A_two : A 2 = Real.log 2 / 2 := by
  simp [A, Finset.sum_range_succ, Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two]

lemma A_eq (n : ℕ) : A n = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) := by
  rw [A, Nat.primesLE_eq_filter_range, Finset.sum_filter]

/-- `log n! = ∑_{p ≤ n} v_p(n!) log p`. -/
lemma log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hp' := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp'.1).mp hp'.2.1, hp'.1⟩
  · intro p _
    simp

/-- Legendre, lower half: `n / p - 1 ≤ v_p(n!)`. -/
lemma legendre_lower (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
  have h1 : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
    simpa using (Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem)
  have h1R : ((n / p : ℕ) : ℝ) ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdm : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n p).symm
  have hmod : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt n hp.pos
  have h2 : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hpR]
    nlinarith [hdm, hmod]
  linarith

/-- Mertens' first theorem, upper half: `A n ≤ log n + log 4` for `n ≥ 1`. -/
lemma A_le (n : ℕ) (hn : 1 ≤ n) : A n ≤ Real.log n + Real.log 4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow : (n : ℝ) * A n - Chebyshev.theta n ≤ Real.log (n.factorial : ℝ) := by
    rw [A_eq, Chebyshev.theta_eq_sum_primesLE_log, log_factorial_eq, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    have h := mul_le_mul_of_nonneg_right (legendre_lower n p hprime) hlog
    calc (n : ℝ) * (Real.log p / p) - Real.log p = ((n : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ _ := h
  have hup : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
      (by exact_mod_cast Nat.factorial_le_pow n)
  have hθ : Chebyshev.theta n ≤ (n : ℝ) * Real.log 4 := by
    rw [mul_comm]
    exact Chebyshev.theta_le_log4_mul_x hnR.le
  have h : (n : ℝ) * A n ≤ (n : ℝ) * (Real.log n + Real.log 4) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left h hnR

/-- Discrete partial summation, by induction. -/
lemma key (N : ℕ) (hN : 2 ≤ N) :
    S N - A N / Real.log N ≤
      (Real.log (Real.log N) - Real.log (Real.log 2)) +
        Real.log 4 * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have e : Real.log 2 / 2 / Real.log 2 = 1 / 2 := by rw [div_right_comm, div_self hl2]
    simp only [Nat.cast_ofNat]
    rw [S_two, A_two, e]
    simp
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hL : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have hL' : Real.log m < Real.log ((m : ℝ) + 1) := Real.log_lt_log hm0 (by linarith)
    have hL'pos : 0 < Real.log ((m : ℝ) + 1) := lt_trans hL hL'
    have hstep : S (m + 1) - A (m + 1) / Real.log ((m : ℝ) + 1) =
        S m - A m / Real.log ((m : ℝ) + 1) := by
      rw [S_succ, A_succ]
      split_ifs with hp
      · have e : Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1) / Real.log ((m : ℝ) + 1) =
            1 / ((m : ℝ) + 1) := by
          rw [div_right_comm, div_self hL'pos.ne']
        rw [add_div, e]
        ring
      · simp
    push_cast
    rw [hstep]
    have hA := A_le m (by omega)
    have hd : 0 ≤ 1 / Real.log m - 1 / Real.log ((m : ℝ) + 1) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hL hL'.le
    have hlog : 1 - Real.log m / Real.log ((m : ℝ) + 1) ≤
        Real.log (Real.log ((m : ℝ) + 1)) - Real.log (Real.log m) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hL'pos hL)
      rw [inv_div, Real.log_div hL'pos.ne' hL.ne'] at h
      exact h
    have hprod : A m * (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1)) ≤
        (Real.log m + Real.log 4) * (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hA hd
    have h1 : Real.log m * (1 / Real.log m) = 1 := mul_one_div_cancel hL.ne'
    have hexp : (Real.log m + Real.log 4) * (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1)) =
        (1 - Real.log m / Real.log ((m : ℝ) + 1)) +
          Real.log 4 * (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1)) := by
      calc (Real.log m + Real.log 4) * (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1))
          = (Real.log m * (1 / Real.log m) - Real.log m / Real.log ((m : ℝ) + 1)) +
              Real.log 4 * (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1)) := by ring
        _ = _ := by rw [h1]
    have hsplit : A m / Real.log m - A m / Real.log ((m : ℝ) + 1) =
        A m * (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1)) := by ring
    have hK : Real.log 4 * (1 / Real.log 2 - 1 / Real.log ((m : ℝ) + 1)) =
        Real.log 4 * (1 / Real.log 2 - 1 / Real.log m) +
          Real.log 4 * (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1)) := by ring
    linarith

/-- The frozen `ParPlan.MertensRecip`, with no hypotheses. -/
theorem mertensRecip : ParPlan.MertensRecip := by
  refine ⟨1 + Real.log 4 / Real.log 2 - Real.log (Real.log 2), fun y hy => ?_⟩
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hn2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hset : (Icc 1 ⌊y⌋₊).filter Nat.Prime = (range (⌊y⌋₊ + 1)).filter Nat.Prime := by
    ext k
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, h⟩, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  have hS : ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) = S ⌊y⌋₊ := by
    rw [hset, Finset.sum_filter, S]
  rw [hS]
  have hnR : (2 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hn2
  have hL : 0 < Real.log (⌊y⌋₊ : ℝ) := Real.log_pos (by linarith)
  have hkey := key ⌊y⌋₊ hn2
  have hA := A_le ⌊y⌋₊ (by omega)
  have hAL : A ⌊y⌋₊ / Real.log (⌊y⌋₊ : ℝ) ≤ 1 + Real.log 4 / Real.log (⌊y⌋₊ : ℝ) := by
    rw [div_le_iff₀ hL, add_mul, one_mul, div_mul_cancel₀ _ hL.ne']
    linarith
  have hnle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hll : Real.log (Real.log (⌊y⌋₊ : ℝ)) ≤ Real.log (Real.log y) :=
    Real.log_le_log hL (Real.log_le_log (by linarith) hnle)
  have hK : Real.log 4 * (1 / Real.log 2 - 1 / Real.log (⌊y⌋₊ : ℝ)) =
      Real.log 4 / Real.log 2 - Real.log 4 / Real.log (⌊y⌋₊ : ℝ) := by ring
  linarith

end Recip1184
