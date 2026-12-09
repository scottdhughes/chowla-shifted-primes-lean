import SharpLogUpper
import OwnerSharpBridge

/-!
# Dyadic assembly for Proposition 4, second sentence (`x (log L) / L` lower bound)

Combines:
- `SharpLogAvg.exists_signMult_ge` (averaging over `H0 < p ≤ Q0`),
- `SharpLogLower.lower_sum_BQ` (lower bound `∑_{q ∈ Qint X} B_q ≥ c1 x / L`),
- `SharpLogUpper.upper_sum_AQ_pos_BQ` (upper bound `∑_{q ∈ Qint X, A_q > 0} B_q ≤ C2 (x / L^{3/2} + M x / L^2)`),

summing over disjoint dyadic intervals `M = 2^k ∈ [2 |ν|, H0 / 4]` (at least `(1/2) log L` values of `k`),
with `H0 = ⌊ε L⌋₊` for `ε = min (1/2) (c1 / (4 C2))`.
-/

namespace SharpLogMain

open Finset Filter SharpLogAvg SharpLogLower SharpLogUpper SharpAvg1551

/-- The new second sentence of Proposition 4 (for all `ν ≠ 0`, even or odd, and all
`2 |ν| ≤ w ≤ exp((log x)^{1/2})`, giving the sharp `x (log L) / L` lower bound). -/
def Body2Log : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x →
    ∀ w : ℝ, (2 * ν.natAbs : ℝ) ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ∃ f : ℕ → ℂ, Sharp.SignMult f ∧
        c * x * Real.log (Real.log x) / Real.log x ≤ ‖Sharp.cramDiff f w ν x‖

/-- Conditional form matching `Sharp.Main2`'s exact four already-proved inputs. -/
def Main2Log : Prop :=
  BV.BVIn → FundLemma.Lower → Moduli.DyadicIn → Moduli.BandEst → Body2Log

private lemma main_eventual (ν : ℤ) {c1 C2 Ccw eps x1 x2 : ℝ}
    (hc1 : 0 < c1) (hCcw : 0 < Ccw) (heps_pos : 0 < eps) (kmin : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      x1 ≤ x ∧ x2 ≤ x ∧ Real.exp 1 ≤ x ∧ 16 ≤ x ∧
      4 * (ν.natAbs : ℝ) + 4 ≤ x ∧
      8 * (2 ^ kmin : ℝ) ≤ eps * Real.log x ∧
      C2 ≤ (c1 / 4) * Real.log x ^ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) * Real.log (Real.log x) ≤
        ((Nat.log 2 (⌊eps * Real.log x⌋₊ / 4) - kmin + 1 : ℕ) : ℝ) ∧
      (Real.log x + 1) ^ 2 ≤ x / 4 ∧
      (Real.log x + Ccw * (Real.log x ^ (1 / 2 : ℝ) + 1)) * Real.sqrt (2 * x) *
        Real.exp (2 * Real.sqrt (Real.log x)) ≤
        (c1 / 8) * x * Real.log (Real.log x) / Real.log x := by
  have hA : ∀ᶠ x : ℝ in atTop, 8 * (2 ^ kmin : ℝ) ≤ eps * Real.log x :=
    (Real.tendsto_log_atTop.const_mul_atTop heps_pos).eventually (eventually_ge_atTop _)
  have hB : ∀ᶠ x : ℝ in atTop, C2 ≤ (c1 / 4) * Real.log x ^ (1 / 2 : ℝ) := by
    have ht := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      Real.tendsto_log_atTop).const_mul_atTop (show (0 : ℝ) < c1 / 4 by positivity)
    exact ht.eventually (eventually_ge_atTop C2)
  have hC : ∀ᶠ x : ℝ in atTop,
      (1 / 2 : ℝ) * Real.log (Real.log x) ≤
        ((Nat.log 2 (⌊eps * Real.log x⌋₊ / 4) - kmin + 1 : ℕ) : ℝ) := by
    have hL_big := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max (16 / eps) 2))
    have hLL_big := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (2 * (kmin : ℝ) + 4 + 2 * (|Real.log (eps / 8)| / Real.log 2)))
    filter_upwards [hL_big, hLL_big] with x hL hLL
    dsimp only [Function.comp_apply] at hLL
    have hL16 : 16 / eps ≤ Real.log x := (le_max_left _ _).trans hL
    have hL2 : 2 ≤ Real.log x := (le_max_right _ _).trans hL
    have hepsL : 16 ≤ eps * Real.log x := by
      have := (div_le_iff₀ heps_pos).mp hL16; linarith
    let H0 := ⌊eps * Real.log x⌋₊
    have hH0_div : (eps / 8) * Real.log x ≤ ((H0 / 4 : ℕ) : ℝ) := by
      have hfl : eps * Real.log x - 1 < (H0 : ℝ) := Nat.sub_one_lt_floor _
      have hdiv : H0 < 4 * (H0 / 4) + 4 := by omega
      have hdivR : (H0 : ℝ) < 4 * ((H0 / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast hdiv
      linarith
    have hpow_gt : (H0 / 4 : ℕ) < 2 ^ (Nat.log 2 (H0 / 4) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (H0 / 4)
    have hpow_R : (eps / 8) * Real.log x < (2 : ℝ) ^ (Nat.log 2 (H0 / 4) + 1) := by
      have h1 : ((H0 / 4 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (H0 / 4) + 1) := by exact_mod_cast hpow_gt
      linarith
    have hlog_ineq := Real.log_lt_log (by positivity) hpow_R
    rw [Real.log_pow, Real.log_mul (by positivity) (by linarith)] at hlog_ineq
    have hlog2_pos : 0 < Real.log 2 := ModuliAux.log_two_pos
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnatlog : Real.log (Real.log x) / Real.log 2 + Real.log (eps / 8) / Real.log 2 - 1 ≤
        (Nat.log 2 (H0 / 4) : ℝ) := by
      have h1 : (Real.log (eps / 8) + Real.log (Real.log x)) / Real.log 2 <
          ((Nat.log 2 (H0 / 4) + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hlog2_pos]; linarith
      push_cast at h1
      rw [add_div] at h1
      linarith
    have hinv2 : (1 : ℝ) ≤ 1 / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le
    have hLL_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
    have hdiv_ge : Real.log (Real.log x) ≤ Real.log (Real.log x) / Real.log 2 := by
      calc Real.log (Real.log x) = Real.log (Real.log x) * 1 := (mul_one _).symm
        _ ≤ Real.log (Real.log x) * (1 / Real.log 2) := mul_le_mul_of_nonneg_left hinv2 hLL_nn
        _ = Real.log (Real.log x) / Real.log 2 := by ring
    have habs_eps : -(|Real.log (eps / 8)| / Real.log 2) ≤ Real.log (eps / 8) / Real.log 2 := by
      have := neg_abs_le (Real.log (eps / 8))
      have h' := div_le_div_of_nonneg_right this hlog2_pos.le
      rwa [neg_div] at h'
    have hge_kmin : (kmin : ℝ) + (1 / 2 : ℝ) * Real.log (Real.log x) ≤ (Nat.log 2 (H0 / 4) : ℝ) := by
      linarith
    have hk : kmin ≤ Nat.log 2 (H0 / 4) := by
      have : (kmin : ℝ) ≤ (Nat.log 2 (H0 / 4) : ℝ) := by linarith
      exact_mod_cast this
    change (1 / 2 : ℝ) * Real.log (Real.log x) ≤ ((Nat.log 2 (H0 / 4) - kmin + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]
    linarith
  have hD_bd : ∀ᶠ x : ℝ in atTop, (Real.log x + 1) ^ 2 ≤ x / 4 := by
    have hlo := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
      (c := (1 / 4 : ℝ)) (by norm_num)
    have hge := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [hlo, hge, eventually_gt_atTop (1 : ℝ)] with x hx hxg hx1
    have hx0 : 0 < x := by linarith
    have hL0 : 0 < Real.log x := Real.log_pos hx1
    have hbound : Real.log x ≤ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_pos hL0,
        abs_of_pos (Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ))] using hx
    have hsum : Real.log x + 1 ≤ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) hsum 2
    have hxsq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    calc (Real.log x + 1) ^ 2 ≤ ((1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) ^ 2 := hsq
      _ = (1 / 4 : ℝ) * (x ^ (1 / 2 : ℝ)) ^ 2 := by ring
      _ = x / 4 := by rw [hxsq]; ring
  have hE_bd : ∀ᶠ x : ℝ in atTop,
      (Real.log x + Ccw * (Real.log x ^ (1 / 2 : ℝ) + 1)) * Real.sqrt (2 * x) *
        Real.exp (2 * Real.sqrt (Real.log x)) ≤
        (c1 / 8) * x * Real.log (Real.log x) / Real.log x := by
    have hLL1 := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (1 : ℝ))
    have hL1 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
    have hexp_sm : ∀ᶠ x : ℝ in atTop, Real.exp (2 * Real.sqrt (Real.log x)) ≤ x ^ (1 / 4 : ℝ) := by
      have h1 := Real.tendsto_log_atTop.eventually
        (ModuliAuxScale.eventually_add_mul_rpow_le (show (1 / 2 : ℝ) < 1 by norm_num)
          (show (0 : ℝ) < 1 by norm_num) 2 0 (show (0 : ℝ) < 1 / 4 by norm_num))
      filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hx0 : 0 < x := by linarith
      rw [Real.rpow_one] at hx
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
      apply Real.exp_le_exp.mpr
      linarith
    have hlog_sm : ∀ᶠ x : ℝ in atTop,
        2 * (1 + 2 * Ccw) * Real.log x ^ 2 ≤ (c1 / 8) * x ^ (1 / 4 : ℝ) := by
      have hlo := (isLittleO_log_rpow_atTop (r := (1 / 16 : ℝ)) (by norm_num)).bound
        (c := (1 : ℝ)) zero_lt_one
      have hge := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).eventually
        (eventually_ge_atTop ((16 * (1 + 2 * Ccw)) / c1))
      filter_upwards [hlo, hge, eventually_gt_atTop (1 : ℝ)] with x hx hxg hx1
      have hx0 : 0 < x := by linarith
      have hL0 : 0 < Real.log x := Real.log_pos hx1
      have hLle : Real.log x ≤ x ^ (1 / 16 : ℝ) := by
        simpa only [Real.norm_eq_abs, one_mul, abs_of_pos hL0,
          abs_of_pos (Real.rpow_pos_of_pos hx0 (1 / 16 : ℝ))] using hx
      have hL2 : Real.log x ^ 2 ≤ x ^ (1 / 8 : ℝ) := by
        calc Real.log x ^ 2 ≤ (x ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ hL0.le hLle 2
          _ = x ^ (1 / 8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      have hcomb : x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      have hc : 2 * (1 + 2 * Ccw) ≤ (c1 / 8) * x ^ (1 / 8 : ℝ) := by
        have := (div_le_iff₀ hc1).mp hxg; linarith
      have h1 : 2 * (1 + 2 * Ccw) * Real.log x ^ 2 ≤
          ((c1 / 8) * x ^ (1 / 8 : ℝ)) * x ^ (1 / 8 : ℝ) :=
        mul_le_mul hc hL2 (sq_nonneg _) (by positivity)
      linarith [show ((c1 / 8) * x ^ (1 / 8 : ℝ)) * x ^ (1 / 8 : ℝ) = (c1 / 8) * x ^ (1 / 4 : ℝ) by
        rw [mul_assoc, hcomb]]
    filter_upwards [hLL1, hL1, hexp_sm, hlog_sm, eventually_ge_atTop (1 : ℝ)]
      with x hLL hL hexp hlog hx1
    dsimp only [Function.comp_apply] at hLL
    have hx0 : 0 < x := by linarith
    have hL0 : 0 < Real.log x := by linarith
    have hL12 : Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x := by
      conv_rhs => rw [← Real.rpow_one (Real.log x)]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have hfac : Real.log x + Ccw * (Real.log x ^ (1 / 2 : ℝ) + 1) ≤ (1 + 2 * Ccw) * Real.log x := by
      have h1 : Real.log x ^ (1 / 2 : ℝ) + 1 ≤ 2 * Real.log x := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hCcw.le
      linarith
    have hsq2x : Real.sqrt (2 * x) ≤ 2 * x ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow x]
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        have := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
        rwa [Real.sqrt_sq (by norm_num)] at this
      exact mul_le_mul_of_nonneg_right hsq2 (Real.rpow_nonneg hx0.le _)
    rw [le_div_iff₀ hL0]
    have hx_eq : x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
    have h1 : (Real.log x + Ccw * (Real.log x ^ (1 / 2 : ℝ) + 1)) * Real.sqrt (2 * x) *
        Real.exp (2 * Real.sqrt (Real.log x)) * Real.log x ≤
        (c1 / 8) * x := by
      calc
        _ ≤ ((1 + 2 * Ccw) * Real.log x) * (2 * x ^ (1 / 2 : ℝ)) * x ^ (1 / 4 : ℝ) * Real.log x := by
          have hstep1 := mul_le_mul hfac hsq2x (Real.sqrt_nonneg _) (by positivity)
          have hstep2 := mul_le_mul hstep1 hexp (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right hstep2 hL0.le
        _ = (2 * (1 + 2 * Ccw) * Real.log x ^ 2) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by ring
        _ ≤ ((c1 / 8) * x ^ (1 / 4 : ℝ)) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx0.le _))
            (Real.rpow_nonneg hx0.le _)
        _ = (c1 / 8) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
        _ = (c1 / 8) * x := by rw [hx_eq]
    have h2 : (c1 / 8) * x ≤ (c1 / 8) * x * Real.log (Real.log x) := by
      calc (c1 / 8) * x = (c1 / 8) * x * 1 := (mul_one _).symm
        _ ≤ (c1 / 8) * x * Real.log (Real.log x) := mul_le_mul_of_nonneg_left hLL (by positivity)
    exact h1.trans h2
  filter_upwards [eventually_ge_atTop (max (max x1 x2) (max (max (Real.exp 1) 16) (4 * (ν.natAbs : ℝ) + 4))),
    hA, hB, hC, hD_bd, hE_bd] with x hx0 hA hB hC hD_bd hE_bd
  exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hx0),
    (le_max_right _ _).trans ((le_max_left _ _).trans hx0),
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hx0)),
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hx0)),
    (le_max_right _ _).trans ((le_max_right _ _).trans hx0),
    hA, hB, hC, hD_bd, hE_bd⟩

/-- Proof of `Main2Log` by dyadic assembly over `M = 2 ^ k ∈ [2 |ν|, H0 / 4]`. -/
theorem main2Log : Main2Log := by
  classical
  intro hBV hLower hD hBand ν hν
  obtain ⟨c1, x1, hc1, hlow⟩ := lower_sum_BQ hBV hLower hD hBand ν hν
  obtain ⟨C2, x2, hC2, hupp⟩ := upper_sum_AQ_pos_BQ hBand ν hν
  obtain ⟨Ccw, hCcw, hcw_unif⟩ := SharpRoughRest1555.uniform_cW hBand
  let eps : ℝ := min (1 / 2 : ℝ) (c1 / (4 * C2))
  have heps_pos : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps_le_half : eps ≤ 1 / 2 := min_le_left _ _
  have heps_C2 : C2 * eps ≤ c1 / 4 := by
    have h1 : eps ≤ c1 / (4 * C2) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left h1 hC2.le
    calc C2 * eps ≤ C2 * (c1 / (4 * C2)) := this
      _ = c1 / 4 := by field_simp
  let kmin : ℕ := Nat.clog 2 (2 * ν.natAbs)
  have hkmin_ge : 2 * ν.natAbs ≤ 2 ^ kmin := Nat.le_pow_clog (by norm_num) _
  have hevent := main_eventual ν (C2 := C2) (x1 := x1) (x2 := x2) hc1 hCcw heps_pos kmin
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hevent
  refine ⟨c1 / 8, x0, by positivity, ?_⟩
  intro x hx w hwlo hwhi
  obtain ⟨hx1, hx2, hxe, hx16, hxν, hHbig, hC2sm, hKcnt, hLsq, hAvgErr⟩ := hx0 x hx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe; rwa [Real.log_exp] at this
  let U : ℕ := ((⌊x⌋₊ : ℤ) + ν).toNat
  let H0 : ℕ := ⌊eps * Real.log x⌋₊
  let Q0 : ℕ := U / (H0 + 1)
  have hνge : -(ν.natAbs : ℤ) ≤ ν := by rcases Int.natAbs_eq ν with h | h <;> omega
  have hνle : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
  have hU_nonneg : (0 : ℤ) ≤ (⌊x⌋₊ : ℤ) + ν := by
    have h1 : (ν.natAbs : ℝ) + 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.sub_one_lt_floor x]
    have h2 : (ν.natAbs : ℤ) + 1 ≤ (⌊x⌋₊ : ℤ) := by exact_mod_cast h1
    omega
  have hUc : (U : ℤ) = (⌊x⌋₊ : ℤ) + ν := Int.toNat_of_nonneg hU_nonneg
  have hUr : (U : ℝ) = (⌊x⌋₊ : ℝ) + (ν : ℝ) := by exact_mod_cast hUc
  have hU_lo : x / 2 ≤ (U : ℝ) := by
    have hfl := Nat.sub_one_lt_floor x
    have hνr : -(ν.natAbs : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hνge
    linarith
  have hU_hi : (U : ℝ) ≤ 2 * x := by
    have hfl := Nat.floor_le hxpos.le
    have hνr : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by
      have h' : (ν : ℝ) ≤ ((ν.natAbs : ℤ) : ℝ) := Int.cast_le.mpr hνle
      simpa only [Int.cast_natCast] using h'
    linarith
  have hH0_le_epsL : (H0 : ℝ) ≤ eps * Real.log x := Nat.floor_le (by positivity)
  have hepsL_le_L : eps * Real.log x ≤ Real.log x := by
    have := mul_le_mul_of_nonneg_right heps_le_half hLpos.le
    linarith
  have hH0_le_L : (H0 : ℝ) ≤ Real.log x := hH0_le_epsL.trans hepsL_le_L
  have hHQ : H0 + 1 ≤ Q0 := by
    dsimp [Q0]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < H0 + 1)]
    have h1 : ((H0 + 1 : ℕ) : ℝ) * ((H0 + 1 : ℕ) : ℝ) ≤ (U : ℝ) := by
      push_cast
      have : (H0 : ℝ) + 1 ≤ Real.log x + 1 := by linarith
      have : ((H0 : ℝ) + 1) ^ 2 ≤ (Real.log x + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) this 2
      linarith
    exact_mod_cast h1
  have hU_lt : U < (H0 + 1) * (Q0 + 1) := by
    dsimp [Q0]; exact Nat.lt_mul_div_succ U (by omega : 0 < H0 + 1)
  -- Uniform bound `M_a` on `|weightCram w n|` for `n ∈ Icc 1 ⌊x⌋₊`.
  let M_a : ℝ := Real.log x + Ccw * (Real.log x ^ (1 / 2 : ℝ) + 1)
  have hMa0 : 0 ≤ M_a := by dsimp [M_a]; positivity
  have hMa : ∀ n ∈ Icc 1 ⌊x⌋₊, |weightCram w n| ≤ M_a := by
    intro n hn
    obtain ⟨hn1, hnx⟩ := mem_Icc.mp hn
    have hcw := hcw_unif x (by linarith) w hwhi
    have hLw_nn : 0 ≤ Moduli.Lw w n := by
      unfold Moduli.Lw
      have hpos := SharpRoughRest1555.Lw_one_pos w
      unfold Moduli.Lw at hpos
      simp only [Nat.primeFactors_one, notMem_empty, IsEmpty.forall_iff, implies_true,
        ite_true, mul_one] at hpos
      split_ifs <;> linarith
    have hLw_le : Moduli.Lw w n ≤ Moduli.Lw w 1 := by
      unfold Moduli.Lw
      have hpos := SharpRoughRest1555.Lw_one_pos w
      unfold Moduli.Lw at hpos
      simp only [Nat.primeFactors_one, notMem_empty, IsEmpty.forall_iff, implies_true,
        ite_true, mul_one] at hpos
      simp only [Nat.primeFactors_one, notMem_empty, IsEmpty.forall_iff, implies_true, ite_true, mul_one]
      split_ifs <;> linarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hn1) ((Nat.le_floor_iff hxpos.le).mp hnx)
    unfold weightCram
    have h1 : |(if n.Prime then Real.log (n : ℝ) else 0) - Moduli.Lw w n| ≤
        |if n.Prime then Real.log (n : ℝ) else 0| + |Moduli.Lw w n| := abs_sub _ _
    have h2 : |if n.Prime then Real.log (n : ℝ) else 0| ≤ Real.log x := by
      split_ifs
      · rwa [abs_of_nonneg hlogn_nn]
      · simp [hLpos.le]
    have h3 : |Moduli.Lw w n| ≤ Ccw * (Real.log x ^ (1 / 2 : ℝ) + 1) := by
      rw [abs_of_nonneg hLw_nn]; exact hLw_le.trans hcw
    dsimp [M_a]; linarith
  -- Apply `SharpLogAvg.exists_signMult_ge`.
  obtain ⟨f, hf, havg⟩ := exists_signMult_ge w ν x H0 Q0 M_a hHQ hU_lt hMa0 hMa
  refine ⟨f, hf, ?_⟩
  -- Dyadic blocks `k ∈ Icc kmin kmax` with `M_k = 2^k ∈ [2 |ν|, H0 / 4]`.
  let kmax : ℕ := Nat.log 2 (H0 / 4)
  let ks : Finset ℕ := Icc kmin kmax
  have hk_range : ∀ k ∈ ks, 2 * ν.natAbs ≤ 2 ^ k ∧ 2 ^ k ≤ H0 / 4 := by
    intro k hk
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
    constructor
    · exact hkmin_ge.trans (Nat.pow_le_pow_right (by norm_num) hlo)
    · have hH0_4_pos : 0 < H0 / 4 := by
        have h1 : 8 ≤ eps * Real.log x := by
          have : (1 : ℝ) ≤ (2 ^ kmin : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ kmin)
          linarith
        have h2 : 8 ≤ H0 := Nat.le_floor (show ((8 : ℕ) : ℝ) ≤ eps * Real.log x by simpa using h1)
        omega
      exact (Nat.pow_le_pow_right (by norm_num) hhi).trans (Nat.pow_log_le_self 2 hH0_4_pos.ne')
  -- Each `Qint (U / 2^k)` is a subset of `hiPrimes Q0 U`, and they are pairwise disjoint!
  have hQsub : ∀ k ∈ ks, Qint ((U : ℝ) / ((2 ^ k : ℕ) : ℝ)) ⊆ hiPrimes Q0 U := by
    intro k hk q hq
    obtain ⟨hqP, hqlo, hqhi⟩ := mem_Qint.mp hq
    have hk_ub : 2 ^ k ≤ H0 / 4 := (hk_range k hk).2
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hq_gt_Q0 : Q0 < q := by
      have hQ0_le : (Q0 : ℝ) ≤ (U : ℝ) / ((H0 + 1 : ℕ) : ℝ) := Nat.cast_div_le
      have hden : 2 * ((2 ^ k : ℕ) : ℝ) < ((H0 + 1 : ℕ) : ℝ) := by
        have : 2 * (2 ^ k) < H0 + 1 := by omega
        exact_mod_cast this
      have hlt : (Q0 : ℝ) < ((U : ℝ) / ((2 ^ k : ℕ) : ℝ)) / 2 := by
        have hUpos : (0 : ℝ) < U := by linarith
        calc (Q0 : ℝ) ≤ (U : ℝ) / ((H0 + 1 : ℕ) : ℝ) := hQ0_le
          _ < (U : ℝ) / (2 * ((2 ^ k : ℕ) : ℝ)) :=
            div_lt_div_of_pos_left hUpos (by positivity) hden
          _ = ((U : ℝ) / ((2 ^ k : ℕ) : ℝ)) / 2 := by ring
      exact_mod_cast hlt.trans hqlo
    have hq_le_U : q ≤ U := by
      have h1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
      have h2 : (U : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (U : ℝ) := div_le_self (Nat.cast_nonneg U) h1
      exact_mod_cast hqhi.trans h2
    exact mem_hiPrimes.mpr ⟨hqP, hq_gt_Q0, hq_le_U⟩
  have hQdisj : Set.PairwiseDisjoint (ks : Set ℕ) (fun k => Qint ((U : ℝ) / ((2 ^ k : ℕ) : ℝ))) := by
    intro k1 _ k2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨_, hlo1, hhi1⟩ := mem_Qint.mp hq1
    obtain ⟨_, hlo2, hhi2⟩ := mem_Qint.mp hq2
    have hUpos : (0 : ℝ) < U := by linarith
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h2le : 2 * 2 ^ k1 ≤ 2 ^ k2 := by
        have : k1 + 1 ≤ k2 := hlt
        calc 2 * 2 ^ k1 = 2 ^ (k1 + 1) := by ring
          _ ≤ 2 ^ k2 := Nat.pow_le_pow_right (by norm_num) this
      have h2leR : 2 * ((2 ^ k1 : ℕ) : ℝ) ≤ ((2 ^ k2 : ℕ) : ℝ) := by exact_mod_cast h2le
      have hcmp : (U : ℝ) / ((2 ^ k2 : ℕ) : ℝ) ≤ ((U : ℝ) / ((2 ^ k1 : ℕ) : ℝ)) / 2 := by
        rw [div_div, mul_comm ((2 ^ k1 : ℕ) : ℝ) 2]
        exact div_le_div_of_nonneg_left hUpos.le (by positivity) h2leR
      linarith
    · have h2le : 2 * 2 ^ k2 ≤ 2 ^ k1 := by
        have : k2 + 1 ≤ k1 := hgt
        calc 2 * 2 ^ k2 = 2 ^ (k2 + 1) := by ring
          _ ≤ 2 ^ k1 := Nat.pow_le_pow_right (by norm_num) this
      have h2leR : 2 * ((2 ^ k2 : ℕ) : ℝ) ≤ ((2 ^ k1 : ℕ) : ℝ) := by exact_mod_cast h2le
      have hcmp : (U : ℝ) / ((2 ^ k1 : ℕ) : ℝ) ≤ ((U : ℝ) / ((2 ^ k2 : ℕ) : ℝ)) / 2 := by
        rw [div_div, mul_comm ((2 ^ k2 : ℕ) : ℝ) 2]
        exact div_le_div_of_nonneg_left hUpos.le (by positivity) h2leR
      linarith
  -- Per-block lower bound `∑_{q ∈ Qint (U / 2^k)} |Δ_q| ≥ (c1 / 2) * x / log x`.
  have hblock : ∀ k ∈ ks,
      (c1 / 2) * x / Real.log x ≤
        ∑ q ∈ Qint ((U : ℝ) / ((2 ^ k : ℕ) : ℝ)), |deltaQ w ν x H0 q| := by
    intro k hk
    let M := 2 ^ k
    have hMlo : 2 * ν.natAbs ≤ M := (hk_range k hk).1
    have hMub : M ≤ H0 / 4 := (hk_range k hk).2
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    have hMH : 2 * M ≤ H0 := by omega
    have hM_le_epsL : (M : ℝ) ≤ eps * Real.log x := by
      have : (M : ℝ) ≤ (H0 : ℝ) := by exact_mod_cast (by omega : M ≤ H0)
      linarith
    have hM_le_L : (M : ℝ) ≤ Real.log x := hM_le_epsL.trans hepsL_le_L
    have hL_bd := hlow x hx1 M hMlo hM_le_L w hwlo hwhi
    have hU_bd := hupp x hx2 M hMlo hM_le_L w hwlo hwhi
    dsimp only at hL_bd hU_bd
    change c1 * x / Real.log x ≤ ∑ q ∈ Qint ((U : ℝ) / (M : ℝ)), BQ w ν x M q at hL_bd
    change (∑ q ∈ Qint ((U : ℝ) / (M : ℝ)), if 0 < AQ ν x M q then BQ w ν x M q else 0) ≤
        C2 * (x / Real.log x ^ (3 / 2 : ℝ) + (M : ℝ) * x / Real.log x ^ 2) at hU_bd
    have hdiff_le :
        (∑ q ∈ Qint ((U : ℝ) / (M : ℝ)), BQ w ν x M q) -
          (∑ q ∈ Qint ((U : ℝ) / (M : ℝ)), if 0 < AQ ν x M q then BQ w ν x M q else 0) ≤
        ∑ q ∈ Qint ((U : ℝ) / (M : ℝ)), |deltaQ w ν x H0 q| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum (fun q hq => BQ_sub_pos_le_abs_deltaQ hM1 hMH (mem_Qint.mp hq).2.1)
    -- Show `C2 * (x / L^{3/2} + M * x / L^2) ≤ (c1 / 2) * x / L`.
    have hU_small : C2 * (x / Real.log x ^ (3 / 2 : ℝ) + (M : ℝ) * x / Real.log x ^ 2) ≤
        (c1 / 2) * x / Real.log x := by
      have hterm1 : C2 * (x / Real.log x ^ (3 / 2 : ℝ)) ≤ (c1 / 4) * x / Real.log x := by
        have hL32 : Real.log x ^ (3 / 2 : ℝ) = Real.log x * Real.log x ^ (1 / 2 : ℝ) := by
          conv_rhs => lhs; rw [← Real.rpow_one (Real.log x)]
          rw [← Real.rpow_add hLpos]; norm_num
        rw [hL32]
        have h1 : C2 / Real.log x ^ (1 / 2 : ℝ) ≤ c1 / 4 :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)).mpr hC2sm
        calc C2 * (x / (Real.log x * Real.log x ^ (1 / 2 : ℝ)))
            = (C2 / Real.log x ^ (1 / 2 : ℝ)) * (x / Real.log x) := by ring
          _ ≤ (c1 / 4) * (x / Real.log x) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (c1 / 4) * x / Real.log x := by ring
      have hterm2 : C2 * ((M : ℝ) * x / Real.log x ^ 2) ≤ (c1 / 4) * x / Real.log x := by
        calc C2 * ((M : ℝ) * x / Real.log x ^ 2)
            ≤ C2 * ((eps * Real.log x) * x / Real.log x ^ 2) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le_epsL hxpos.le) (sq_nonneg _))
                hC2.le
          _ = (C2 * eps) * (x / Real.log x) := by field_simp
          _ ≤ (c1 / 4) * (x / Real.log x) := mul_le_mul_of_nonneg_right heps_C2 (by positivity)
          _ = (c1 / 4) * x / Real.log x := by ring
      rw [mul_add]
      calc C2 * (x / Real.log x ^ (3 / 2 : ℝ)) + C2 * ((M : ℝ) * x / Real.log x ^ 2)
          ≤ (c1 / 4) * x / Real.log x + (c1 / 4) * x / Real.log x := add_le_add hterm1 hterm2
        _ = (c1 / 2) * x / Real.log x := by ring
    change (c1 / 2) * x / Real.log x ≤ ∑ q ∈ Qint ((U : ℝ) / (M : ℝ)), |deltaQ w ν x H0 q|
    calc (c1 / 2) * x / Real.log x
        = c1 * x / Real.log x - (c1 / 2) * x / Real.log x := by ring
      _ ≤ (∑ q ∈ Qint ((U : ℝ) / (M : ℝ)), BQ w ν x M q) -
            (∑ q ∈ Qint ((U : ℝ) / (M : ℝ)), if 0 < AQ ν x M q then BQ w ν x M q else 0) :=
          sub_le_sub hL_bd (hU_bd.trans hU_small)
      _ ≤ ∑ q ∈ Qint ((U : ℝ) / (M : ℝ)), |deltaQ w ν x H0 q| := hdiff_le
  -- Sum over all `k ∈ ks`.
  have htot_hi :
      (c1 / 4) * x * Real.log (Real.log x) / Real.log x ≤
        ∑ q ∈ hiPrimes Q0 U, |deltaQ w ν x H0 q| := by
    have hbiUnion_sub : ks.biUnion (fun k => Qint ((U : ℝ) / ((2 ^ k : ℕ) : ℝ))) ⊆ hiPrimes Q0 U :=
      Finset.biUnion_subset.mpr hQsub
    have hkmin_le_kmax : kmin ≤ kmax := by
      have h8 : 8 * 2 ^ kmin ≤ H0 :=
        Nat.le_floor (show ((8 * 2 ^ kmin : ℕ) : ℝ) ≤ eps * Real.log x by push_cast; exact hHbig)
      have hpow : 2 ^ kmin ≤ H0 / 4 := by omega
      exact Nat.le_log_of_pow_le (by norm_num) hpow
    have hcard_ks : ((ks.card : ℕ) : ℝ) = ((kmax - kmin + 1 : ℕ) : ℝ) := by
      dsimp [ks]; rw [Nat.card_Icc]; congr 1; omega
    calc
      (c1 / 4) * x * Real.log (Real.log x) / Real.log x
          = ((1 / 2 : ℝ) * Real.log (Real.log x)) * ((c1 / 2) * x / Real.log x) := by ring
      _ ≤ (ks.card : ℝ) * ((c1 / 2) * x / Real.log x) := by
        rw [hcard_ks]
        exact mul_le_mul_of_nonneg_right hKcnt (by positivity)
      _ = ∑ _k ∈ ks, (c1 / 2) * x / Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ ks, ∑ q ∈ Qint ((U : ℝ) / ((2 ^ k : ℕ) : ℝ)), |deltaQ w ν x H0 q| :=
        Finset.sum_le_sum hblock
      _ = ∑ q ∈ ks.biUnion (fun k => Qint ((U : ℝ) / ((2 ^ k : ℕ) : ℝ))), |deltaQ w ν x H0 q| :=
        (Finset.sum_biUnion hQdisj).symm
      _ ≤ ∑ q ∈ hiPrimes Q0 U, |deltaQ w ν x H0 q| :=
        Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub (fun _ _ _ => abs_nonneg _)
  -- Bound the averaging error term by `(c1 / 8) * x * log(log x) / log x`.
  have herr_avg :
      M_a * Real.sqrt (U : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ)) ≤
        (c1 / 8) * x * Real.log (Real.log x) / Real.log x := by
    have h1 : Real.sqrt (U : ℝ) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hU_hi
    have h2 : Real.exp (2 * Real.sqrt (H0 : ℝ)) ≤ Real.exp (2 * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH0_le_L) (by norm_num))
    calc
      M_a * Real.sqrt (U : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ))
          ≤ M_a * Real.sqrt (2 * x) * Real.exp (2 * Real.sqrt (Real.log x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hMa0) h2 (Real.exp_pos _).le (by positivity)
      _ ≤ (c1 / 8) * x * Real.log (Real.log x) / Real.log x := hAvgErr
  change (∑ q ∈ hiPrimes Q0 U, |deltaQ w ν x H0 q|) -
      M_a * Real.sqrt (U : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ)) ≤ ‖Sharp.cramDiff f w ν x‖ at havg
  calc (c1 / 8) * x * Real.log (Real.log x) / Real.log x
      = (c1 / 4) * x * Real.log (Real.log x) / Real.log x -
          (c1 / 8) * x * Real.log (Real.log x) / Real.log x := by ring
    _ ≤ (∑ q ∈ hiPrimes Q0 U, |deltaQ w ν x H0 q|) -
          M_a * Real.sqrt (U : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ)) :=
        sub_le_sub htot_hi herr_avg
    _ ≤ ‖Sharp.cramDiff f w ν x‖ := havg

/-! ## Chain-expression corollaries matching Theorem 3 (`thm:cramer`) and Proposition 4 -/

/-- Proposition 4, second sentence, in the exact expression of Theorem 3 (`OwnerSharpBridge.cramExpr`)
for EVERY `B0 > 0` and EVERY `ν ≠ 0`. -/
theorem body2Log_chain (h : Body2Log) (B0 : ℝ) (hB0 : 0 < B0) :
    ∀ ν : ℤ, ν ≠ 0 → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ w : ℝ, Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ∃ f : ℕ → ℂ, Mob.MultD f ∧ (∀ n : ℕ, f n = 1 ∨ f n = -1) ∧
          c * x * Real.log (Real.log x) / Real.log x ≤ ‖OwnerSharpBridge.cramExpr f w ν x‖ := by
  intro ν hν
  obtain ⟨c, x1, hc, h1⟩ := h ν hν
  have hthresh : ∀ᶠ x : ℝ in atTop, (2 * ν.natAbs : ℝ) ≤ Real.log x ^ B0 :=
    ((tendsto_rpow_atTop hB0).comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨x2, hx2⟩ := eventually_atTop.mp hthresh
  refine ⟨c, max x1 x2, hc, ?_⟩
  intro x hx w hwlo hwhi
  have hw2ν : (2 * ν.natAbs : ℝ) ≤ w := (hx2 x ((le_max_right x1 x2).trans hx)).trans hwlo
  obtain ⟨f, hf, hbd⟩ := h1 x ((le_max_left x1 x2).trans hx) w hw2ν hwhi
  exact ⟨f, OwnerSharpBridge.multD_of_signMult hf, hf.2.2,
    (OwnerSharpBridge.cramDiff_eq f w ν x) ▸ hbd⟩

/-- Theorem 3 (`thm:cramer`) cannot hold with `o(x (log L) / L)` uniformly in `f`, for ANY real `B0`
and ANY `ν ≠ 0`. -/
theorem cram_sharp_log (h : Body2Log) (B0 : ℝ) (ν : ℤ) (hν : ν ≠ 0) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (f : ℕ → ℂ) (w : ℝ), Mob.MultD f →
        Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖OwnerSharpBridge.cramExpr f w ν x‖ ≤ ε * x * Real.log (Real.log x) / Real.log x := by
  intro hsmall
  obtain ⟨c, x1, hc, hlarge⟩ := h ν hν
  obtain ⟨x2, hsm⟩ := hsmall (c / 2) (by positivity)
  -- Pick `x` large enough that `max (log x ^ B0) (2 |ν|) ≤ exp((log x)^{1/2})` and `log(log x) > 0`.
  have hev : ∀ᶠ x : ℝ in atTop,
      x1 ≤ x ∧ x2 ≤ x ∧ Real.exp (Real.exp 1) ≤ x ∧
      Real.log x ^ B0 ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) ∧
      (2 * ν.natAbs : ℝ) ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) := by
    have hB0_ev : ∀ᶠ x : ℝ in atTop, Real.log x ^ B0 ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) := by
      have hsmB := ((isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).const_mul_left B0).bound
        (c := 1) zero_lt_one
      filter_upwards [Real.tendsto_log_atTop.eventually hsmB, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hL := Real.log_pos hx1
      rw [Real.rpow_def_of_pos hL]
      apply Real.exp_le_exp.mpr
      have hb : |B0 * Real.log (Real.log x)| ≤ Real.log x ^ (1 / 2 : ℝ) := by
        simpa only [Real.norm_eq_abs, one_mul, abs_of_pos (Real.rpow_pos_of_pos hL _)] using hx
      exact (le_abs_self _).trans (by simpa only [mul_comm] using hb)
    have h2ν_ev : ∀ᶠ x : ℝ in atTop, (2 * ν.natAbs : ℝ) ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) :=
      (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
        Real.tendsto_log_atTop)).eventually (eventually_ge_atTop _)
    filter_upwards [eventually_ge_atTop (max (max x1 x2) (Real.exp (Real.exp 1))), hB0_ev, h2ν_ev]
      with x hx h1 h2
    exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hx),
      (le_max_right _ _).trans ((le_max_left _ _).trans hx),
      (le_max_right _ _).trans hx, h1, h2⟩
  obtain ⟨x, hx1, hx2, hxee, hB0_le, h2ν_le⟩ := hev.exists
  let w : ℝ := max (Real.log x ^ B0) (2 * ν.natAbs : ℝ)
  have hw_B0 : Real.log x ^ B0 ≤ w := le_max_left _ _
  have hw_2ν : (2 * ν.natAbs : ℝ) ≤ w := le_max_right _ _
  have hw_hi : w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) := max_le hB0_le h2ν_le
  obtain ⟨f, hf, hbd⟩ := hlarge x hx1 w hw_2ν hw_hi
  rw [OwnerSharpBridge.cramDiff_eq] at hbd
  have hle := hbd.trans (hsm x hx2 f w (OwnerSharpBridge.multD_of_signMult hf) hw_B0 hw_hi)
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxee
  have hL_ge : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxee; rwa [Real.log_exp] at this
  have hLpos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hL_ge
  have hLLpos : 0 < Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hL_ge; rw [Real.log_exp] at this; linarith
  have hgap : (c / 2) * x * Real.log (Real.log x) / Real.log x <
      c * x * Real.log (Real.log x) / Real.log x := by
    apply div_lt_div_of_pos_right _ hLpos
    apply mul_lt_mul_of_pos_right _ hLLpos
    exact mul_lt_mul_of_pos_right (by linarith) hxpos
  exact (not_lt_of_ge hle) hgap

end SharpLogMain
