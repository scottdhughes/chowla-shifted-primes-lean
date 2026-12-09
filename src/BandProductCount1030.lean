import BandProductCore1030

noncomputable section
open scoped BigOperators

namespace BandPort1030.CountLocal

theorem log_ratio_pos (c : ℝ) (hc : 1 < c) : 0 < Real.log (8 * c) := by
  apply Real.log_pos
  linarith

theorem log_width (c κ L : ℝ) (hc : 1 < c) (hL : 1 ≤ L) (i : ℕ) :
    Real.log (c * width c κ L i) =
      Real.log c + κ * Real.log L + (i : ℝ) * Real.log (8 * c) := by
  have hc0 : 0 < c := by linarith
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < 8 * c := by positivity
  have hpow0 : 0 < L ^ κ := Real.rpow_pos_of_pos hL0 κ
  have hai0 : 0 < (8 * c) ^ i := pow_pos ha0 i
  rw [width, Real.log_mul hc0.ne' (mul_pos hpow0 hai0).ne',
    Real.log_mul hpow0.ne' hai0.ne', Real.log_rpow hL0, Real.log_pow]
  ring

theorem band_iff_index (c κ θ L : ℝ) (hc : 1 < c) (hL : 1 ≤ L) (i : ℕ) :
    c * width c κ L i ≤ L ^ θ ↔ (i : ℝ) ≤ t c κ θ L - rho c := by
  have hc0 : 0 < c := by linarith
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < 8 * c := by positivity
  have hleft : 0 < c * width c κ L i := by
    dsimp [width]
    exact mul_pos hc0 (mul_pos (Real.rpow_pos_of_pos hL0 κ) (pow_pos ha0 i))
  rw [← Real.log_le_log_iff hleft (Real.rpow_pos_of_pos hL0 θ),
    log_width c κ L hc hL i, Real.log_rpow hL0]
  unfold t rho
  rw [← sub_div, le_div_iff₀ (log_ratio_pos c hc)]
  constructor <;> intro h <;> nlinarith

theorem count_index (c κ θ L : ℝ) (hc : 1 < c) (hL : 1 ≤ L) (i : ℕ) :
    i < count c κ θ L ↔ c * width c κ L i ≤ L ^ θ := by
  rw [Core.count_floor_index, band_iff_index c κ θ L hc hL i]

theorem rho_lt_one (c : ℝ) (hc : 1 < c) : rho c < 1 := by
  have hc0 : 0 < c := by linarith
  unfold rho
  rw [div_lt_one (log_ratio_pos c hc)]
  apply Real.log_lt_log hc0
  linarith

theorem count_bounds (c κ θ L : ℝ) (hc : 1 < c) (hκθ : κ < θ) (hL : 1 ≤ L) :
    t c κ θ L - rho c < (count c κ θ L : ℝ) ∧
    (count c κ θ L : ℝ) ≤ t c κ θ L + 1 - rho c := by
  have ht : 0 ≤ t c κ θ L := by
    unfold t
    exact div_nonneg (mul_nonneg (sub_pos.mpr hκθ).le (Real.log_nonneg hL))
      (log_ratio_pos c hc).le
  have hrho := rho_lt_one c hc
  exact ⟨Core.count_lower c κ θ L, Core.count_upper c κ θ L (by linarith)⟩

theorem count_threshold (c κ θ L : ℝ) (hc : 1 < c) (hκθ : κ < θ)
    (hL : 1 ≤ L) (K : ℕ) (hK : 1 ≤ K) : K ≤ count c κ θ L ↔
    Real.exp ((Real.log c + ((K : ℝ) - 1) * Real.log (8 * c)) / (θ - κ)) ≤ L := by
  have hA := log_ratio_pos c hc
  have hd : 0 < θ - κ := sub_pos.mpr hκθ
  have hL0 : 0 < L := by linarith
  have hK0 : K ≠ 0 := by omega
  rw [count, Nat.le_floor_iff' hK0]
  rw [← Real.le_log_iff_exp_le hL0, div_le_iff₀ hd]
  unfold t rho
  have heq : 1 + (θ - κ) * Real.log L / Real.log (8 * c) -
      Real.log c / Real.log (8 * c) =
      1 + ((θ - κ) * Real.log L - Real.log c) / Real.log (8 * c) := by ring
  rw [heq]
  constructor
  · intro h
    have h' : (K : ℝ) - 1 ≤
        ((θ - κ) * Real.log L - Real.log c) / Real.log (8 * c) := by linarith
    have h'' := (le_div_iff₀ hA).mp h'
    nlinarith
  · intro h
    have h' : ((K : ℝ) - 1) * Real.log (8 * c) ≤
        (θ - κ) * Real.log L - Real.log c := by nlinarith
    have h'' := (le_div_iff₀ hA).mpr h'
    linarith

theorem count_statement : CountStatement := by
  intro c κ θ L hc hκ hκθ hL
  have hb := count_bounds c κ θ L hc hκθ hL
  exact ⟨count_index c κ θ L hc hL, hb.1, hb.2,
    fun K hK => count_threshold c κ θ L hc hκθ hL K hK⟩

end BandPort1030.CountLocal
