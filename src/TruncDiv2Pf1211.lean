import TruncPlan

/-! Draft proof of `TruncPlan.Div2`, the divisor bound. Fresh namespace. -/

namespace TruncDiv2Pf1211

open Finset

theorem factor_le (ε : ℝ) (hε : 0 < ε) (p v : ℕ) (hp : 2 ≤ p) :
    ((v : ℝ) + 1) ≤
      (if (p : ℝ) ^ ε < 2 then max 1 (1 / (ε * Real.log 2)) else 1) * ((p : ℝ) ^ ε) ^ v := by
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  split_ifs with h
  · have hl : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos (by norm_num))
    have h2 : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
    have h3 : ((2 : ℝ) ^ ε) ^ v ≤ ((p : ℝ) ^ ε) ^ v := pow_le_pow_left₀ (by positivity) h2 v
    have h4 : 1 + v * (ε * Real.log 2) ≤ ((2 : ℝ) ^ ε) ^ v := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      have := Real.add_one_le_exp (Real.log 2 * (ε * v))
      nlinarith
    have hB1 : (1 : ℝ) ≤ max 1 (1 / (ε * Real.log 2)) := le_max_left _ _
    have h5 : 1 / (ε * Real.log 2) ≤ max 1 (1 / (ε * Real.log 2)) := le_max_right _ _
    have h6 : 1 / (ε * Real.log 2) * (ε * Real.log 2) = 1 := by field_simp
    have hB2 : 1 ≤ max 1 (1 / (ε * Real.log 2)) * (ε * Real.log 2) := by nlinarith
    calc (v : ℝ) + 1 ≤ max 1 (1 / (ε * Real.log 2)) * (1 + v * (ε * Real.log 2)) := by nlinarith
      _ ≤ max 1 (1 / (ε * Real.log 2)) * ((p : ℝ) ^ ε) ^ v :=
        mul_le_mul_of_nonneg_left (h4.trans h3) (by linarith)
  · push_neg at h
    have h7 : (2 : ℝ) ^ v ≤ ((p : ℝ) ^ ε) ^ v := pow_le_pow_left₀ (by norm_num) h v
    have h8 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) v
    norm_num at h8
    linarith

theorem div2 : TruncPlan.Div2 := by
  intro ε hε
  have hB1 : (1 : ℝ) ≤ max 1 (1 / (ε * Real.log 2)) := le_max_left _ _
  refine ⟨(max 1 (1 / (ε * Real.log 2))) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1), by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hd : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0]; push_cast; rfl
  have hnε : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rw [← Real.finset_prod_rpow _ _ (fun p _ => by positivity)]
    refine prod_congr rfl fun p _ => ?_
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0, ← Real.rpow_mul hp0, mul_comm]
  have hfac : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      (if (p : ℝ) ^ ε < 2 then max 1 (1 / (ε * Real.log 2)) else 1) * ((p : ℝ) ^ ε) ^ (n.factorization p) :=
    fun p hp => factor_le ε hε p _ (Nat.prime_of_mem_primeFactors hp).two_le
  have hc : ∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then max 1 (1 / (ε * Real.log 2)) else (1 : ℝ)) ≤
      (max 1 (1 / (ε * Real.log 2))) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hB1
    calc _ ≤ (Finset.range (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1)).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_range]
          have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
          have hlt : (p : ℝ) < 2 ^ (1 / ε) := by
            have := Real.rpow_lt_rpow (by positivity) hp.2 (by positivity : (0 : ℝ) < 1 / ε)
            rwa [← Real.rpow_mul hp0, mul_one_div_cancel hε.ne', Real.rpow_one] at this
          have h' : p ≤ ⌊(2 : ℝ) ^ (1 / ε)⌋₊ := Nat.le_floor hlt.le
          omega
      _ = _ := Finset.card_range _
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hd
    _ ≤ ∏ p ∈ n.primeFactors, ((if (p : ℝ) ^ ε < 2 then max 1 (1 / (ε * Real.log 2)) else 1) *
          ((p : ℝ) ^ ε) ^ (n.factorization p)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) hfac
    _ = (∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then max 1 (1 / (ε * Real.log 2)) else 1)) *
          (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hnε]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end TruncDiv2Pf1211
