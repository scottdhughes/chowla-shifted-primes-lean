import SieveL1543Core
import ModuliDimension1506

/-! unit, part 3: the level of the sieve inside the range of Bombieri-Vinogradov at the height `P'`
(step (6)), and the assembly: `SieveL1543.sieveL : ModuliLowPlan.SieveL`.
Choice of constants: `Ks` from `BandEst` (uniform dimension), `B2, K2` from `BVIn` at `A = 3` (n16's
two-height form), then for the given `B`: `F0 = 4 s max(B, 1) + 4` with `s = 11 + 10 log Ks`; `E = 2 K2`. -/

namespace SieveL1543
open Finset Filter ModuliPlan ModuliLowPlan SieveL1543Geom SieveL1543Core

/-- Polynomial against exponential: `C (2u)^B2 ≤ exp(u/4)` for `u` large. -/
lemma poly_le_exp (C B2 : ℝ) (hC : 0 < C) :
    ∀ᶠ u : ℝ in atTop, C * (2 * u) ^ B2 ≤ Real.exp (u / 4) := by
  have h2 : 0 < C * 2 ^ B2 := by positivity
  have ho := (isLittleO_rpow_exp_pos_mul_atTop B2 (by norm_num : (0:ℝ) < 1/4)).bound
    (show (0:ℝ) < 1 / (C * 2 ^ B2) by positivity)
  filter_upwards [ho, eventually_ge_atTop (0 : ℝ)] with u hu hu0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu0 _),
    abs_of_nonneg (Real.exp_pos _).le] at hu
  rw [Real.mul_rpow (by norm_num) hu0]
  have hk : C * 2 ^ B2 * u ^ B2 ≤ Real.exp (1/4 * u) := by
    calc C * 2 ^ B2 * u ^ B2 ≤ C * 2 ^ B2 * (1 / (C * 2 ^ B2) * Real.exp (1/4 * u)) :=
          mul_le_mul_of_nonneg_left hu h2.le
      _ = Real.exp (1/4 * u) := by
        rw [← mul_assoc, mul_one_div_cancel h2.ne', one_mul]
  have he : Real.exp (1/4 * u) = Real.exp (u / 4) := by congr 1; ring
  calc C * (2 ^ B2 * u ^ B2) = C * 2 ^ B2 * u ^ B2 := by ring
    _ ≤ Real.exp (1/4 * u) := hk
    _ = Real.exp (u / 4) := he

/-- The level `z^s` lies below `√P'/(log P')^B2` when `w_N ≤ log P' ≤ 2 w_N` and `w_N` is large,
for `F ≥ 4 s max(B,1) + 4`. -/
lemma level_le {Ks B B2 F u0 : ℝ} {N : ℕ} {x yy : ℝ} (hKs : 1 ≤ Ks) (hB2 : 0 < B2)
    (hF : 4 * sieveS Ks * max B 1 + 4 ≤ F)
    (hu0 : ∀ u, u0 ≤ u → 2 ^ sieveS Ks * (2 * u) ^ B2 ≤ Real.exp (u / 4))
    (hwl : u0 ≤ wLastL N F x) (ht : 0 < Real.log (Real.log x)) (hL : 1 ≤ Real.log x)
    (hylo : wLastL N F x ≤ Real.log yy) (hyhi : Real.log yy ≤ 2 * wLastL N F x)
    (hyy : 0 < yy) :
    sieveD Ks B x ≤ Real.sqrt yy / Real.log yy ^ B2 := by
  have hs : 11 ≤ sieveS Ks := ModuliSieveCore.sieveS_ge hKs
  have hm : 1 ≤ max B 1 := le_max_right _ _
  have hL0 : 0 < Real.log x := by linarith
  have hF0 : 0 < F := by nlinarith
  have h16 : (1:ℝ) ≤ 16 ^ N := one_le_pow₀ (by norm_num)
  have hu_eq : wLastL N F x = F * Real.log (Real.log x) * 16 ^ N := by
    rw [wLastL_eq]; rfl
  have hu_pos : 0 < wLastL N F x := by rw [hu_eq]; positivity
  have hmst : max B 1 * Real.log (Real.log x) * sieveS Ks ≤ wLastL N F x / 4 := by
    rw [hu_eq]
    have h1 : F * Real.log (Real.log x) ≤ F * Real.log (Real.log x) * 16 ^ N :=
      le_mul_of_one_le_right (by positivity) h16
    have h2 : (4 * sieveS Ks * max B 1) * Real.log (Real.log x) ≤ F * Real.log (Real.log x) :=
      mul_le_mul_of_nonneg_right (by linarith) ht.le
    nlinarith
  have hW1 : 1 ≤ W B x := Real.one_le_rpow hL (by linarith)
  have hz2W : (z B x : ℝ) ≤ 2 * W B x := by
    have := Nat.floor_le (by linarith : 0 ≤ W B x)
    unfold z; push_cast; linarith
  have hD1 : sieveD Ks B x ≤ (2 * W B x) ^ sieveS Ks := by
    unfold sieveD
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hz2W (by linarith)
  have hD2 : (2 * W B x) ^ sieveS Ks =
      2 ^ sieveS Ks * Real.exp (max B 1 * Real.log (Real.log x) * sieveS Ks) := by
    rw [Real.mul_rpow (by norm_num) (by linarith), W, Real.rpow_def_of_pos hL0, ← Real.exp_mul]
    have : Real.log (Real.log x) * max B 1 * sieveS Ks =
        max B 1 * Real.log (Real.log x) * sieveS Ks := by ring
    rw [this]
  have hD : sieveD Ks B x ≤ 2 ^ sieveS Ks * Real.exp (wLastL N F x / 4) := by
    calc sieveD Ks B x ≤ (2 * W B x) ^ sieveS Ks := hD1
      _ = 2 ^ sieveS Ks * Real.exp (max B 1 * Real.log (Real.log x) * sieveS Ks) := hD2
      _ ≤ 2 ^ sieveS Ks * Real.exp (wLastL N F x / 4) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmst) (by positivity)
  have hlogpos : 0 < Real.log yy := lt_of_lt_of_le hu_pos hylo
  have hsqrt : Real.exp (wLastL N F x / 2) ≤ Real.sqrt yy := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hyy]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpow : Real.log yy ^ B2 ≤ (2 * wLastL N F x) ^ B2 :=
    Real.rpow_le_rpow hlogpos.le hyhi hB2.le
  have hpow0 : 0 < Real.log yy ^ B2 := Real.rpow_pos_of_pos hlogpos _
  have h2u : 0 < (2 * wLastL N F x) ^ B2 := Real.rpow_pos_of_pos (by linarith) _
  have hkey : 2 ^ sieveS Ks * Real.exp (wLastL N F x / 4) * (2 * wLastL N F x) ^ B2 ≤
      Real.exp (wLastL N F x / 2) := by
    have h0 := hu0 _ hwl
    have he : Real.exp (wLastL N F x / 2) =
        Real.exp (wLastL N F x / 4) * Real.exp (wLastL N F x / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]
    have hexp := Real.exp_pos (wLastL N F x / 4)
    nlinarith
  calc sieveD Ks B x ≤ 2 ^ sieveS Ks * Real.exp (wLastL N F x / 4) := hD
    _ ≤ Real.exp (wLastL N F x / 2) / (2 * wLastL N F x) ^ B2 := by
      rw [le_div_iff₀ h2u]; exact hkey
    _ ≤ Real.sqrt yy / Real.log yy ^ B2 :=
      div_le_div₀ (by positivity) hsqrt hpow0 hpow

/-- Intermediate (i) of the plan, exactly as frozen. -/
theorem sieveL : ModuliLowPlan.SieveL := by
  intro hBV hLower hBand
  obtain ⟨Ks, hKs, hDim⟩ := (ModuliDimension1506.main hBand).2
  obtain ⟨B2, hB2, K2, hK2, hBVl⟩ := ModuliLowAux1533.BVIn_two_heights_level hBV
  intro B
  refine ⟨4 * sieveS Ks * max B 1 + 4, ?_⟩
  intro N F hF ν _hν
  have hs11 : 11 ≤ sieveS Ks := ModuliSieveCore.sieveS_ge hKs
  have hm1 : 1 ≤ max B 1 := le_max_right _ _
  have hF0 : 0 < F := by nlinarith
  have hFm : max B 1 + 1 ≤ F := by nlinarith
  obtain ⟨u0, hu0⟩ := eventually_atTop.mp (poly_le_exp (2 ^ sieveS Ks) B2 (by positivity))
  have hev : ∀ᶠ x : ℝ in atTop,
      (∀ h ∈ moduliL ν N F x, ∀ a : PrefixL N F x, SliceL ν N F x h (prefixProdL N F x a)) ∧
      u0 ≤ wLastL N F x ∧ Real.log 2 ≤ Real.log (Real.log x) ∧ 2 ≤ Real.log x ∧ 0 ≤ x := by
    filter_upwards [slice_eventually ν N hF0,
      (wLastL_tendsto N hF0).eventually (eventually_ge_atTop u0),
      loglog_tendsto.eventually (eventually_ge_atTop (Real.log 2)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2), eventually_ge_atTop (0:ℝ)]
      with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨xs, hxs⟩ := eventually_atTop.mp hev
  refine ⟨2 * K2, xs, mul_nonneg (by norm_num) hK2, ?_⟩
  intro x hx h hh a
  obtain ⟨hSl, hwl, ht2, hL2, hx0⟩ := hxs x hx
  have hm := mem_moduliL hh
  have ht : 0 < Real.log (Real.log x) := lt_of_lt_of_le (Real.log_pos (by norm_num)) ht2
  have hs0 : 0 ≤ startL F x := mul_nonneg hF0.le ht.le
  have hW : 2 ≤ W B x := le_trans hL2 (Real.self_le_rpow_of_one_le (by linarith) hm1)
  have hzexp : (z B x : ℝ) ≤ Real.exp (startL F x) := by
    have hW0 : 0 ≤ W B x := by linarith
    have hz2W : (z B x : ℝ) ≤ 2 * W B x := by
      have := Nat.floor_le hW0
      unfold z; push_cast; linarith
    have hWe : W B x = Real.exp (Real.log (Real.log x) * max B 1) := by
      rw [W, Real.rpow_def_of_pos (by linarith)]
    calc (z B x : ℝ) ≤ 2 * W B x := hz2W
      _ = Real.exp (Real.log 2 + Real.log (Real.log x) * max B 1) := by
        rw [hWe, Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (startL F x) := by
        apply Real.exp_le_exp.mpr
        unfold startL
        nlinarith
  have ha_avoid : ∀ q : ℕ, q.Prime → (q : ℝ) < (z B x : ℝ) → ¬ q ∣ prefixProdL N F x a :=
    fun q hq hqz => prefix_avoid a hs0 hq (lt_of_lt_of_le hqz hzexp)
  have hp_avoid : ∀ q : ℕ, q.Prime → (q : ℝ) < (z B x : ℝ) →
      ∀ p ∈ lastPrimesL ν N F x h (prefixProdL N F x a), ¬ q ∣ p := by
    intro q hq hqz p hp
    have hpp := last_gt hs0 hp
    exact small_not_dvd_large_prime hq hpp.1 (lt_of_lt_of_le hqz hzexp) hpp.2
  have hslice := hSl h hh a
  obtain ⟨ha0, hy1, hwy1, hy2w, -, -, -, -⟩ := hslice
  have hy12 := y1_le_y2 ν ha0 (by omega : 0 < h) hx0
  have hlev : sieveD Ks B x ≤ Real.sqrt (y2 ν h (prefixProdL N F x a) x) /
      Real.log (y2 ν h (prefixProdL N F x a) x) ^ B2 :=
    level_le hKs hB2 hF hu0 hwl ht (by linarith)
      (hwy1.trans (Real.log_le_log (by linarith) hy12)) hy2w (by linarith)
  exact ⟨hSl h hh a, sieve_one hLower hKs hDim hBVl (hSl h hh a) (by omega) hm.2.2.2.1
    hm.2.2.2.2 hx0 hW ha_avoid hp_avoid hlev⟩

end SieveL1543
