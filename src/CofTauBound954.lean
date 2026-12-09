import CofPins

/-!
Proof for the frozen pin: `CofPins.Tau3Bound` is provable as frozen.
`τ(n) = ∏_{p | n} (a_p + 1) ≤ ∏_{p | n} h(p) (p^ε)^{a_p} = (∏ h(p)) n^ε` with `h(p) = 1` for `p^ε ≥ 2` and
`h(p) = B = max(1, 1/(ε log 2))` for the primes `p < 2^{1/ε}`, of which there are fewer than `M`.
-/

namespace CofTauBound954

open Finset

lemma factor_le (ε : ℝ) (hε : 0 < ε) (p k : ℕ) (hp : p.Prime) :
    ((k : ℝ) + 1) ≤
      (if (p : ℝ) < (2 : ℝ) ^ (1 / ε) then max 1 (1 / (ε * Real.log 2)) else 1) *
        ((p : ℝ) ^ ε) ^ k := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ p := by linarith
  split_ifs with hsmall
  · -- small prime: `(p^ε)^k ≥ (1+δ)^k ≥ 1 + kδ`, `δ = ε log 2`
    set δ := ε * Real.log 2 with hδ
    have hδ0 : 0 < δ := mul_pos hε (Real.log_pos (by norm_num))
    have h2e : 1 + δ ≤ (2 : ℝ) ^ ε := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := Real.add_one_le_exp (Real.log 2 * ε)
      rw [hδ]; linarith [mul_comm ε (Real.log 2)]
    have hpe : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    have hpow : 1 + (k : ℝ) * δ ≤ ((p : ℝ) ^ ε) ^ k := by
      calc 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := one_add_mul_le_pow (by linarith) k
        _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by linarith) (le_trans h2e hpe) k
    set B := max 1 (1 / δ) with hB
    have hB1 : 1 ≤ B := le_max_left _ _
    have hBδ : 1 ≤ B * δ := by
      have : 1 / δ ≤ B := le_max_right _ _
      rw [div_le_iff₀ hδ0] at this
      linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc (k : ℝ) + 1 ≤ B * (1 + (k : ℝ) * δ) := by nlinarith
      _ ≤ B * ((p : ℝ) ^ ε) ^ k := mul_le_mul_of_nonneg_left hpow (by linarith)
  · -- large prime: `p^ε ≥ 2`, `(p^ε)^k ≥ 2^k ≥ k + 1`
    have hge : (2 : ℝ) ^ (1 / ε) ≤ p := le_of_not_gt hsmall
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have h3 : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hge hε.le
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_mul_cancel₀ hε.ne',
        Real.rpow_one] at h3
    have hpow : 1 + (k : ℝ) * 1 ≤ ((p : ℝ) ^ ε) ^ k := by
      calc 1 + (k : ℝ) * 1 ≤ (1 + 1) ^ k := one_add_mul_le_pow (by norm_num) k
        _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) (by linarith) k
    linarith

lemma tau_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set B := max 1 (1 / (ε * Real.log 2)) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  set M := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1 with hM
  refine ⟨B ^ M, by positivity, fun n hn => ?_⟩
  set S := n.primeFactors
  set h : ℕ → ℝ := fun p => if (p : ℝ) < (2 : ℝ) ^ (1 / ε) then B else 1 with hh
  -- `τ(n) = ∏ (a_p + 1)`
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ S, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]; push_cast; rfl
  -- `n^ε = ∏ (p^ε)^{a_p}`
  have hn' : (n : ℝ) = ∏ p ∈ S, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast; rfl
  have hne : (n : ℝ) ^ ε = ∏ p ∈ S, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    rw [hn', ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    apply Finset.prod_congr rfl
    intro p _
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
      ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
  -- the product of the `h p`
  have hprod : ∏ p ∈ S, h p ≤ B ^ M := by
    have e1 : ∏ p ∈ S, h p = B ^ (S.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / ε))).card := by
      rw [hh, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [e1]
    apply pow_le_pow_right₀ hB1
    have hsub : S.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / ε)) ⊆ Finset.range M := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range, hM]
      have : p ≤ ⌊(2 : ℝ) ^ (1 / ε)⌋₊ := Nat.le_floor hp.2.le
      omega
    simpa using Finset.card_le_card hsub
  have hfac : ∀ p ∈ S, ((n.factorization p : ℝ) + 1) ≤ h p * ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    intro p hp
    exact factor_le ε hε p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
  calc (n.divisors.card : ℝ) = ∏ p ∈ S, ((n.factorization p : ℝ) + 1) := hcard
    _ ≤ ∏ p ∈ S, (h p * ((p : ℝ) ^ ε) ^ (n.factorization p)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) hfac
    _ = (∏ p ∈ S, h p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hne]
    _ ≤ B ^ M * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hprod (by positivity)

theorem tau3Bound : CofPins.Tau3Bound := by
  intro c hc
  obtain ⟨C, hC0, hC⟩ := tau_le (c / 3) (by positivity)
  refine ⟨C ^ 3, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow hc.ne']
  have h1 := hC n hn.ne'
  have h0 : (0 : ℝ) ≤ (n.divisors.card : ℝ) := Nat.cast_nonneg _
  calc (n.divisors.card : ℝ) ^ 3 ≤ (C * (n : ℝ) ^ (c / 3)) ^ 3 := pow_le_pow_left₀ h0 h1 3
    _ = C ^ 3 * (n : ℝ) ^ c := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (c / 3)), ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num

end CofTauBound954
