import Mathlib
import OmegaSDDefs
import OmegaSDPlan

/-!
# Proof of `OmegaSDPlan.BinomDz` (draft plan n4, sha256 af62e100a76b2e1a...)

`∑_j d_{-α}(p^j) t^j = (1 - t)^α` for real `α` and `|t| < 1`, from Mathlib's binomial series
`Real.one_add_rpow_hasFPowerSeriesOnBall_zero` at `x = -t`.
-/

namespace OmegaSDPf_BinomDz

open OmegaSD OmegaSDPlan

/-- `Ring.choose a n = (-1)^n d_{-a}(p^n)` in `ℂ`. -/
theorem choose_eq_neg_one_pow_mul_dzPP (a : ℂ) (n : ℕ) :
    Ring.choose a n = (-1) ^ n * dzPP (-a) n := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, dzPP, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_ascPochhammer, smul_eq_mul]
  field_simp
  have h2 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h2, mul_one]

theorem main : OmegaSDPlan.BinomDz := by
  intro α t ht
  have hball : (-t) ∈ Metric.eball (0 : ℝ) 1 := by
    have h' : ‖-t‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs, abs_neg]; simpa using ht
    simpa [Metric.mem_eball, enorm_eq_nnnorm] using h'
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hball
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    zero_add] at hs
  have hs' := (Complex.hasSum_ofReal).mpr hs
  have h1 : (1 + -t) = 1 - t := by ring
  rw [h1] at hs'
  convert hs' using 1
  funext j
  push_cast
  rw [choose_eq_neg_one_pow_mul_dzPP, neg_pow]
  have : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(dzPP (-(α : ℂ)) j * (t : ℂ) ^ j)) * this

end OmegaSDPf_BinomDz
