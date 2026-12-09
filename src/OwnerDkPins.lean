import DkModelDefs
import OwnerTitch2

/-! Audit proofs of the pins of `DkModelDefs`: its three pins (`LwPin`, `OnePin`, `RangePin`). -/

namespace OwnerDkPins

open Finset Titch DkModel Filter

theorem primes_le_three : (Icc 1 3).filter Nat.Prime = {2, 3} := by decide

theorem cZ_three : cZ 3 = 3 := by
  unfold cZ
  have : ⌊(3 : ℝ)⌋₊ = 3 := Nat.floor_ofNat 3
  rw [this, primes_le_three]
  norm_num

theorem cZ_lt_two (w : ℝ) (h1 : 1 ≤ w) (h2 : w < 2) : cZ w = 1 := by
  unfold cZ
  have hf : ⌊w⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> norm_num <;> linarith
  rw [hf]
  have : (Icc 1 1).filter Nat.Prime = ∅ := by decide
  rw [this, Finset.prod_empty]

theorem lwPin : DkModel.LwPin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Lw
    rw [if_pos (by simp), cZ_three, mul_one]
  · unfold Lw
    have h5 : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by norm_num)
    rw [if_pos (by rw [h5]; intro p hp; rw [Finset.mem_singleton.mp hp]; norm_num), cZ_three, mul_one]
  · unfold Lw
    have h2 : 2 ∈ (6 : ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by norm_num, by norm_num, by norm_num⟩
    rw [if_neg (by intro hall; have := hall 2 h2; norm_num at this), mul_zero]
  · intro w n h1 h2 _
    unfold Lw
    rw [if_pos, cZ_lt_two w h1 h2, mul_one]
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith

theorem dk_one (n : ℕ) (hn : 1 ≤ n) : dk 1 n = 1 := by
  show (((ArithmeticFunction.zeta ^ 1 : ArithmeticFunction ℕ) n : ℕ) : ℂ) = 1
  rw [pow_one, ArithmeticFunction.zeta_apply, if_neg (by omega)]
  norm_num

theorem onePin : DkModel.OnePin := by
  intro hM h hh
  obtain ⟨K, x0, hK⟩ := hM 1 h le_rfl hh
  refine ⟨K, x0, fun x w hx hw2 hwh hwe => ?_⟩
  have h1 := hK x w hx hw2 hwh hwe
  have hQ : Q 1 h (Real.log x) = 1 := OwnerTitch.onePin h (Real.log x) hh
  have hsum : ∑ n ∈ Icc 1 ⌊x⌋₊, ((Lw w n : ℝ) : ℂ) * atInt (dk 1) ((n : ℤ) + h) =
      ((∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + h), Lw w n : ℝ) : ℂ) := by
    rw [Finset.sum_filter, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold atInt
    by_cases hpos : 0 < (n : ℤ) + h
    · rw [if_pos hpos, if_pos hpos, dk_one _ (by omega), mul_one]
    · rw [if_neg hpos, if_neg hpos, mul_zero, Complex.ofReal_zero]
  rw [hsum, hQ, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
  have e : x * Real.log x ^ (1 - 1) * Real.log w ^ (1 - 1) / w +
      x * Real.exp (-Real.log x / (9 * ((1 : ℕ) : ℝ) * Real.log w)) =
      x / w + x * Real.exp (-Real.log x / (9 * Real.log w)) := by
    norm_num
  rw [e] at h1
  exact h1

/-- For every `c > 0` and `r > 0`, eventually `log L ≤ c L^r`. -/
theorem log_le_eventually (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ c * L ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound hc
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL h1
  have h2 : 0 ≤ Real.log L := Real.log_nonneg h1
  have h3 : 0 ≤ L ^ r := Real.rpow_nonneg (by linarith) r
  rwa [Real.norm_of_nonneg h2, Real.norm_of_nonneg h3] at hL

theorem rangePin : DkModel.RangePin := by
  intro h B hB
  have hB0 : 0 < B := by linarith
  have e3 := log_le_eventually (1 / B) (1 / 2) (by positivity) (by norm_num)
  have e4 : ∀ᶠ L : ℝ in atTop, max 2 (((|h| : ℤ) : ℝ) + 1) ≤ L := eventually_ge_atTop _
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually (e3.and e4))
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨c3, c4⟩ := hx0 x hx
  set L : ℝ := Real.log x
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) c4
  have hLh : ((|h| : ℤ) : ℝ) + 1 ≤ L := le_trans (le_max_right _ _) c4
  have hL0 : 0 < L := by linarith
  have hwL : L ≤ L ^ B := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) hB
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← Real.exp_log (Real.rpow_pos_of_pos hL0 B), Real.exp_le_exp, Real.log_rpow hL0]
  have := mul_le_mul_of_nonneg_left c3 hB0.le
  rwa [← mul_assoc, mul_one_div_cancel hB0.ne', one_mul] at this


end OwnerDkPins
