import SqVrError1431

noncomputable section
open Classical Finset Filter Asymptotics
open SqVrArithmetic1431 SqVrReindex1431 SqVrTail1431 SqVrError1431
namespace SqVrAsymptotic1431

lemma eventually_log_affine (a b q ε : ℝ) (hq : 0 < q) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, a * Real.log t + b ≤ ε * t^q := by
  have hlog := isLittleO_log_rpow_atTop hq
  have h : (fun t : ℝ => a * Real.log t + b) =o[atTop] (fun t : ℝ => t^q) :=
    (hlog.const_mul_left a).add (Real.isLittleO_const_log_atTop.trans hlog)
  filter_upwards [h.bound hε, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0 q)] at ht
  exact (le_abs_self _).trans ht

lemma range_logs (x y : ℝ) (hx : Real.exp 4 ≤ x)
    (hylo : x^(1/2 : ℝ)/2 ≤ y) (hyhi : y ≤ x) :
    0 < x ∧ 0 < y ∧ 4 ≤ Real.log x ∧ 1 ≤ Real.log y ∧
      Real.log x / 2 - Real.log 2 ≤ Real.log y ∧ Real.log y ≤ Real.log x := by
  have hx0 : 0 < x := (Real.exp_pos 4).trans_le hx
  have hy0 : 0 < y := (div_pos (Real.rpow_pos_of_pos hx0 _) (by norm_num)).trans_le hylo
  have hL4 : 4 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hx
  have hylog := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hx0 (1/2 : ℝ)) (by norm_num)) hylo
  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx0] at hylog
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  exact ⟨hx0, hy0, hL4, by linarith, by linarith, Real.log_le_log hy0 hyhi⟩

lemma log_level (B L Y : ℝ) (hY : 1 ≤ Y) (hYL : Y ≤ L) (r : ℕ) (hr : 1 ≤ r)
    (hrY : (r : ℝ) ≤ Y^B) : Real.log (r : ℝ) ≤ max B 0 * Real.log L := by
  have hY0 : 0 < Y := by linarith
  have hL1 : 1 ≤ L := hY.trans hYL
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hlog := Real.log_le_log hr0 hrY
  rw [Real.log_rpow hY0] at hlog
  have hlogY := Real.log_nonneg hY
  have hlogL := Real.log_nonneg hL1
  calc
    _ ≤ B * Real.log Y := hlog
    _ ≤ max B 0 * Real.log Y := mul_le_mul_of_nonneg_right (le_max_left _ _) hlogY
    _ ≤ max B 0 * Real.log L := mul_le_mul_of_nonneg_left (Real.log_le_log hY0 hYL) (le_max_right _ _)

lemma analytic_bound (C B : ℝ) (hC : 1 ≤ C) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ,
      x^(1/2 : ℝ)/2 ≤ y → y ≤ x → ∀ w : ℝ,
      3 ≤ w → w ≤ Real.exp (Real.log x ^ (1/2 : ℝ)) →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log y ^ B →
      1 ≤ y ∧ C^4 * Real.log w ^ 4 *
        Real.exp ((Real.log (r : ℝ) - Real.log y / 100) / Real.log w) ≤
          Real.exp (-(Real.log x ^ (1/2 : ℝ)) / 300) := by
  have hb1 := eventually_log_affine (max B 0) (Real.log 2 / 100) 1 (1/1000) (by norm_num) (by norm_num)
  have hb2 := eventually_log_affine 2 (4 * Real.log C) (1/2) (1/1500) (by norm_num) (by norm_num)
  have hxev : ∀ᶠ x : ℝ in atTop,
      Real.exp 4 ≤ x ∧
      max B 0 * Real.log (Real.log x) + Real.log 2 / 100 ≤ Real.log x / 1000 ∧
      4 * Real.log C + 2 * Real.log (Real.log x) ≤ Real.log x ^ (1/2 : ℝ) / 1500 := by
    filter_upwards [eventually_ge_atTop (Real.exp 4),
      Real.tendsto_log_atTop.eventually hb1, Real.tendsto_log_atTop.eventually hb2] with x hx h1 h2
    exact ⟨hx, by simpa [Real.rpow_one, div_eq_mul_inv, mul_comm] using h1,
      by simpa [div_eq_mul_inv, mul_comm, add_comm] using h2⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hxev
  refine ⟨x0, ?_⟩
  intro x hx y hylo hyhi w hw3 hwhi r hr1 hrhi
  obtain ⟨hx4, hb1, hb2⟩ := hx0 x hx
  obtain ⟨hxpos, hypos, hL4, hY1, hylog, hyloghi⟩ := range_logs x y hx4 hylo hyhi
  have hy1 : 1 ≤ y := by
    have h := Real.exp_le_exp.mpr (show 0 ≤ Real.log y by linarith)
    simpa only [Real.exp_zero, Real.exp_log hypos] using h
  refine ⟨hy1, ?_⟩
  let L := Real.log x
  let s := L^(1/2 : ℝ)
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hspos : 0 < s := Real.rpow_pos_of_pos hLpos _
  have hsq : s^2 = L := by
    dsimp [s]
    rw [← Real.rpow_two, ← Real.rpow_mul hLpos.le]
    norm_num
  have hwlogpos : 0 < Real.log w := Real.log_pos (by linarith)
  have hwlogs : Real.log w ≤ s := by
    have := Real.log_le_log (show 0 < w by linarith) hwhi
    simpa only [Real.log_exp] using this
  have hrlog := log_level B L (Real.log y) hY1 hyloghi r hr1 hrhi
  have hnum : Real.log (r : ℝ) - Real.log y / 100 ≤ -L / 250 := by
    dsimp [L] at *
    linarith
  have hexp : (Real.log (r : ℝ) - Real.log y / 100) / Real.log w ≤ -s / 250 := by
    apply (div_le_iff₀ hwlogpos).mpr
    have hslog : s * Real.log w ≤ L := by nlinarith
    linarith
  have hlogsp : Real.log s = (1/2 : ℝ) * Real.log L := by
    exact Real.log_rpow hLpos _
  have hpref : C^4 * Real.log w ^ 4 ≤ Real.exp (s / 1500) := by
    have hCpos : 0 < C := by linarith
    calc
      C^4 * Real.log w ^ 4 ≤ C^4 * s^4 := by gcongr
      _ = Real.exp (4 * Real.log C + 4 * Real.log s) := by
        have hc := Real.exp_nat_mul (Real.log C) 4
        have hs := Real.exp_nat_mul (Real.log s) 4
        norm_num only [Nat.cast_ofNat, Real.exp_log hCpos] at hc
        norm_num only [Nat.cast_ofNat, Real.exp_log hspos] at hs
        rw [Real.exp_add, hc, hs]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [hlogsp]
        dsimp [s, L] at *
        linarith
  calc
    _ ≤ Real.exp (s / 1500) * Real.exp (-s / 250) := by
      exact mul_le_mul hpref (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-s / 300) := by
      rw [← Real.exp_add, neg_div, ← sub_eq_add_neg, SqVrPolynomial1431.exponential_budget]

end SqVrAsymptotic1431
