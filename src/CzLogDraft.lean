import CramerPlan
import MertensFirstDefs
import MertensV3TransferDefs

/-!
# CzLogDraft: a local draft proof of `CramerPlan.CzLog` (not frozen, not submitted)

Part 1 (`log z ≤ cZ z` for `z ≥ 1`) from Mathlib only: the Euler product over the primes `≤ N`
(`EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum` with `f n = 1/n`) dominates
`∑_{n ≤ N} 1/n ≥ log (N + 1)` (`log_add_one_le_harmonic`).
Part 2 (`cZ w ≤ C log w` for `w ≥ 2`) from the Mertens pack's quantitative band estimate
(`MertensV3.PartialSummation` applied to `MertensV3.First`) at `w' = log 2`, `c = log w / log 2`:
`∑_{2 < p ≤ w} 1/p ≤ log c + C0 / log 2`, with `log (p/(p-1)) ≤ 1/(p-1) ≤ 1/p + 2/p²` and `∑ 1/n² ≤ 2`.
-/

namespace CzLogDraft

open Finset

/-- `∑' n, 1/p^n = p/(p-1)` for a prime `p`. -/
theorem tsum_inv_prime_pow {p : ℕ} (hp : p.Prime) :
    ∑' n : ℕ, (((p ^ n : ℕ) : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hfun : (fun n : ℕ => (((p ^ n : ℕ) : ℝ))⁻¹) = fun n : ℕ => ((p : ℝ)⁻¹) ^ n := by
    funext n
    push_cast
    rw [inv_pow]
  rw [hfun, tsum_geometric_of_lt_one h0 h1]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hsub : (1 - (p : ℝ)⁻¹) = ((p : ℝ) - 1) / p := by
    field_simp
  rw [hsub, inv_div]

/-- `∑_{1 ≤ m ≤ N} 1/m ≤ ∏_{p ≤ N} p/(p-1)`. -/
theorem harmonic_le_prod (N : ℕ) :
    ∑ m ∈ Icc 1 N, ((m : ℝ))⁻¹ ≤
      ∏ p ∈ (Icc 1 N).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) := by
  let f : ℕ → ℝ := fun m => ((m : ℝ))⁻¹
  have hf1 : f 1 = 1 := by simp [f]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n _
    show (((m * n : ℕ) : ℝ))⁻¹ = ((m : ℝ))⁻¹ * ((n : ℝ))⁻¹
    push_cast
    rw [mul_inv]
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖f (p ^ n)‖) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hfun : (fun n : ℕ => ‖f (p ^ n)‖) = fun n : ℕ => ((p : ℝ)⁻¹) ^ n := by
      funext n
      simp only [f]
      push_cast
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow]
    rw [hfun]
    exact summable_geometric_of_lt_one h0 h1
  obtain ⟨-, hH⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf1 hmul hsum (Icc 1 N)
  have hH2 : HasSum ((Nat.factoredNumbers (Icc 1 N)).indicator f)
      (∏ p ∈ Icc 1 N with p.Prime, ∑' n : ℕ, f (p ^ n)) := hasSum_subtype_iff_indicator.1 hH
  have hnn : ∀ i, i ∉ Icc 1 N → 0 ≤ (Nat.factoredNumbers (Icc 1 N)).indicator f i := by
    intro i _
    apply Set.indicator_nonneg
    intro m _
    simp only [f]
    positivity
  have hle := sum_le_hasSum (Icc 1 N) hnn hH2
  have hEq : ∑ i ∈ Icc 1 N, (Nat.factoredNumbers (Icc 1 N)).indicator f i =
      ∑ m ∈ Icc 1 N, ((m : ℝ))⁻¹ := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [Set.indicator_of_mem]
    rw [Nat.mem_factoredNumbers]
    rw [mem_Icc] at hm
    refine ⟨by omega, fun p hp => ?_⟩
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hple := Nat.le_of_mem_primeFactorsList hp
    rw [mem_Icc]
    exact ⟨hpp.one_lt.le, hple.trans hm.2⟩
  have hProd : ∏ p ∈ Icc 1 N with p.Prime, ∑' n : ℕ, f (p ^ n) =
      ∏ p ∈ (Icc 1 N).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    exact tsum_inv_prime_pow (mem_filter.1 hp).2
  rw [hEq, hProd] at hle
  exact hle

/-- Part 1 of `CzLog`: `log z ≤ cZ z` for `z ≥ 1`. -/
theorem part1 : ∀ z : ℝ, 1 ≤ z → Real.log z ≤ Rough.cZ z := by
  intro z hz
  have hz0 : 0 < z := by linarith
  have hlt : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
  have h1 : Real.log z ≤ Real.log ((⌊z⌋₊ : ℝ) + 1) := Real.log_le_log hz0 hlt.le
  have h2 : Real.log ((⌊z⌋₊ : ℝ) + 1) ≤ ∑ m ∈ Icc 1 ⌊z⌋₊, ((m : ℝ))⁻¹ := by
    have := log_add_one_le_harmonic ⌊z⌋₊
    simpa [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using this
  have h3 := harmonic_le_prod ⌊z⌋₊
  unfold Rough.cZ
  linarith

/-- Part 2 of `CzLog`: `cZ w ≤ C log w` for `w ≥ 2`, from the Mertens pack's band estimate. -/
theorem part2 (hF : MertensV3.First) (hT : MertensV3.PartialSummation) :
    ∃ C : ℝ, ∀ w : ℝ, 2 ≤ w → Rough.cZ w ≤ C * Real.log w := by
  obtain ⟨C0, _hC0, hband⟩ := hT.2.2 hF
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.exp (9 / 2 + C0 / Real.log 2) / Real.log 2, ?_⟩
  intro w hw
  have hw0 : 0 < w := by linarith
  have hlw : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  set c : ℝ := Real.log w / Real.log 2 with hc
  have hc1 : 1 ≤ c := by
    rw [hc, le_div_iff₀ hl2]
    linarith
  have hc0 : 0 < c := by linarith
  have hcl : c * Real.log 2 = Real.log w := by
    rw [hc]
    field_simp
  have hV := hband c hc1 (Real.log 2) le_rfl
  set P' : Finset ℕ := (Finset.range (⌊Real.exp (c * Real.log 2)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (Real.log 2) < (p : ℝ)) with hP'
  have hVs : Band.Vsum c (Real.log 2) = ∑ p ∈ P', (1 : ℝ) / p := rfl
  have hVle : ∑ p ∈ P', (1 : ℝ) / p ≤ Real.log c + C0 / Real.log 2 := by
    rw [← hVs]
    have := (abs_le.1 hV).2
    linarith
  set P : Finset ℕ := (Icc 1 ⌊w⌋₊).filter Nat.Prime with hP
  have hsub : P ⊆ insert 2 P' := by
    intro p hp
    rw [hP, mem_filter, mem_Icc] at hp
    rcases eq_or_ne p 2 with h | h
    · rw [h]
      exact mem_insert_self _ _
    · apply mem_insert_of_mem
      rw [hP', mem_filter, mem_range, hcl, Real.exp_log hw0,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      refine ⟨by omega, hp.2, ?_⟩
      have h2p : 2 < p := lt_of_le_of_ne hp.2.two_le (Ne.symm h)
      exact_mod_cast h2p
  have h2notin : (2 : ℕ) ∉ P' := by
    rw [hP', mem_filter, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    intro h
    have h22 := h.2.2
    norm_num at h22
  have hsum1 : ∑ p ∈ P, (1 : ℝ) / p ≤ 1 / 2 + ∑ p ∈ P', (1 : ℝ) / p := by
    calc ∑ p ∈ P, (1 : ℝ) / p ≤ ∑ p ∈ insert 2 P', (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      _ = 1 / 2 + ∑ p ∈ P', (1 : ℝ) / p := by
          rw [Finset.sum_insert h2notin]
          norm_num
  have hsum2 : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have hsub2 : P ⊆ Ioo 0 (⌊w⌋₊ + 1) := by
      intro p hp
      rw [hP, mem_filter, mem_Icc] at hp
      rw [mem_Ioo]
      omega
    calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ p ∈ Ioo 0 (⌊w⌋₊ + 1), ((p : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun i _ _ => by positivity)
      _ ≤ 2 / (((0 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le 0 (⌊w⌋₊ + 1)
      _ = 2 := by norm_num
  have hterm : ∀ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / p + 2 * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hp
    rw [hP, mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hp0 : 0 < (p : ℝ) := by linarith
    have key : (1 : ℝ) / ((p : ℝ) - 1) - (1 / p + 2 * ((p : ℝ) ^ 2)⁻¹) =
        -((p : ℝ) - 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
      field_simp
      ring
    have hneg : -((p : ℝ) - 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · positivity
    linarith
  have hprod : Rough.cZ w ≤ Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    unfold Rough.cZ
    rw [← hP]
    apply Finset.prod_le_prod₀
    · intro p hp
      rw [hP, mem_filter] at hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      apply div_nonneg <;> linarith
    · intro p hp
      rw [hP, mem_filter] at hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hrw : (p : ℝ) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) + 1 := by
        field_simp
        ring
      rw [hrw]
      exact Real.add_one_le_exp _
  have hS : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ≤ 9 / 2 + C0 / Real.log 2 + Real.log c := by
    calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ≤ ∑ p ∈ P, ((1 : ℝ) / p + 2 * ((p : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum hterm
      _ = ∑ p ∈ P, (1 : ℝ) / p + 2 * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 9 / 2 + C0 / Real.log 2 + Real.log c := by linarith
  calc Rough.cZ w ≤ Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)) := hprod
    _ ≤ Real.exp (9 / 2 + C0 / Real.log 2 + Real.log c) := Real.exp_le_exp.2 hS
    _ = Real.exp (9 / 2 + C0 / Real.log 2) * c := by rw [Real.exp_add, Real.exp_log hc0]
    _ = Real.exp (9 / 2 + C0 / Real.log 2) / Real.log 2 * Real.log w := by
        rw [hc]
        ring

/-- `CramerPlan.CzLog` from the Mertens pack (`MertensV3.First` and its band estimate
`MertensV3.PartialSummation`); part 1 needs no hypothesis (`part1`). -/
theorem czLog_of (hF : MertensV3.First) (hT : MertensV3.PartialSummation) : CramerPlan.CzLog :=
  ⟨part1, part2 hF hT⟩

end CzLogDraft
