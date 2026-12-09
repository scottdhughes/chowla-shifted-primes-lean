import WCramPlan
import MobDefsPins1034

/-! Draft: `WCPlan.MarkedTerm` (step (2)) from `Trunc.Body2`, by the proof of
`MarkedTermDraft.markedTerm_of` (Cramer) with `Trunc.Body2` at `C` in place of `Cof2.Cof2Body` and the
bounds `|ξ(p)| ≤ C`, `|γ(h)| ≤ d_C(h)` passed through unchanged. `B` of the statement is `max B_Body2 0`;
`Body2` is applied with `θ'` at the scale `y`, `Cflat = max Cflat0 1`: for large `x`, `log y ≥ L/3`,
`Cflat log log y ≤ L^κ ≤ X.w i`, `c X.w i ≤ L^θ ≤ (L/3)^{θ'} ≤ (log y)^{θ'}` (`MobPlan.DefsPins` (3), closed by
`MobPins1034.main`), `(log y)^B ≤ L^{max B 0} ≤ w`, `w ≤ exp(L^{1/2}) ≤ exp((L/3)^{1−κ}) ≤ exp((log y)^{1−κ})`,
and `K y (log y)^{−Asv} ≤ max K 0 · 3^{Asv} y L^{−Asv}`. Gate shape: `pg lean <WCPlan.MarkedTerm>
--file MobPinsBase1034.lean --file MobDefsPins1034.lean --file WCMarkedTerm1272.lean --module WCMarkedTerm1272
--decl WCMarkedTerm1272.markedTerm`. -/

namespace WCMarkedTerm1272

open Finset Filter

/-- `K L^b ≤ L^{b+a}` for large `L`, when `a > 0`. -/
lemma ev_gap {a b K : ℝ} (ha : 0 < a) : ∀ᶠ L : ℝ in atTop, K * L ^ b ≤ L ^ (b + a) := by
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop K, eventually_gt_atTop (0 : ℝ)]
    with L h1 h0
  rw [Real.rpow_add h0]
  have hb : 0 < L ^ b := Real.rpow_pos_of_pos h0 b
  nlinarith

/-- `K log L ≤ L^a` for large `L`, when `a > 0` and `K > 0`. -/
lemma ev_log {a K : ℝ} (ha : 0 < a) (hK : 0 < K) : ∀ᶠ L : ℝ in atTop, K * Real.log L ≤ L ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).bound (show (0 : ℝ) < 1 / K by positivity)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with L hL hL0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 a)] at hL
  calc K * Real.log L ≤ K * |Real.log L| := mul_le_mul_of_nonneg_left (le_abs_self _) hK.le
    _ ≤ K * (1 / K * L ^ a) := mul_le_mul_of_nonneg_left hL hK.le
    _ = L ^ a := by field_simp

theorem markedTerm_of (hP : MobPlan.DefsPins) : WCPlan.MarkedTerm := by
  intro hBody2 C hC Asv hAsv
  obtain ⟨B, hB⟩ := hBody2 C hC Asv hAsv
  refine ⟨max B 0, ?_⟩
  intro c κ θ θ' fa hc hκ hθ hθθ' hsum hfa
  have hθ'pos : 0 < θ' := lt_trans hθ hθθ'
  obtain ⟨K0, hK0, Cflat0, hCf⟩ := hB c κ θ' fa hc hκ hθ'pos hsum hfa
  refine ⟨K0, hK0, ?_⟩
  intro ν hν
  set Cflat : ℝ := max Cflat0 1 with hCflat
  have hCflat1 : (1 : ℝ) ≤ Cflat := le_max_right _ _
  have hCflatpos : (0 : ℝ) < Cflat := by linarith
  obtain ⟨C, x0, hC⟩ := hCf Cflat (le_max_left _ _) ν hν
  have hκ1 : κ < 1 / 2 := by linarith
  -- the conditions for large `x`
  have hE1 : ∀ᶠ x : ℝ in atTop, x0 ≤ x ^ (1 / 2 : ℝ) / 2 := by
    filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (2 * x0)]
      with x hx
    linarith
  have hEL : ∀ᶠ L : ℝ in atTop, (6 * Real.log 2 ≤ L ∧ 3 ≤ L) ∧ Cflat * Real.log L ≤ L ^ κ ∧
      (3 : ℝ) ^ θ' * L ^ θ ≤ L ^ θ' ∧ (3 : ℝ) ^ (1 - κ) * L ^ (1 / 2 : ℝ) ≤ L ^ (1 - κ) := by
    have h4 := ev_gap (a := θ' - θ) (b := θ) (K := (3 : ℝ) ^ θ') (by linarith)
    have h5 := ev_gap (a := 1 / 2 - κ) (b := 1 / 2) (K := (3 : ℝ) ^ (1 - κ)) (by linarith)
    filter_upwards [eventually_ge_atTop (6 * Real.log 2), eventually_ge_atTop (3 : ℝ),
      ev_log hκ hCflatpos, h4, h5] with L hL1 hL2 hL3 hL4 hL5
    refine ⟨⟨hL1, hL2⟩, hL3, ?_, ?_⟩
    · have : θ + (θ' - θ) = θ' := by ring
      rwa [this] at hL4
    · have : (1 / 2 : ℝ) + (1 / 2 - κ) = 1 - κ := by ring
      rwa [this] at hL5
  have hev : ∀ᶠ x : ℝ in atTop, 1 < x ∧ x0 ≤ x ^ (1 / 2 : ℝ) / 2 ∧
      ((6 * Real.log 2 ≤ Real.log x ∧ 3 ≤ Real.log x) ∧ Cflat * Real.log (Real.log x) ≤ Real.log x ^ κ ∧
      (3 : ℝ) ^ θ' * Real.log x ^ θ ≤ Real.log x ^ θ' ∧
      (3 : ℝ) ^ (1 - κ) * Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x ^ (1 - κ)) :=
    (eventually_gt_atTop (1 : ℝ)).and (hE1.and (Real.tendsto_log_atTop.eventually hEL))
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 hev
  refine ⟨max C 0 * (3 : ℝ) ^ Asv, X0, ?_⟩
  intro x hx y hy1 hy2 T X hT hTX ξ γ w hξ hγ hw1 hw2
  obtain ⟨hx1, hx0, ⟨hL6, hL3⟩, hflat, hth, hhalf⟩ := hX0 x hx
  set L := Real.log x with hLdef
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L := by linarith
  have hsqrt : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hypos : 0 < y := by linarith
  -- `log y ≥ L / 3`
  have hlogy : L / 3 ≤ Real.log y := by
    have h1 : Real.log (x ^ (1 / 2 : ℝ) / 2) ≤ Real.log y := Real.log_le_log (by positivity) hy1
    rw [Real.log_div hsqrt.ne' (by norm_num), Real.log_rpow hxpos] at h1
    linarith
  have hlogyL : Real.log y ≤ L := Real.log_le_log hypos hy2
  have hlogy1 : 1 ≤ Real.log y := by linarith
  have hlogypos : 0 < Real.log y := by linarith
  have hL3pos : 0 < L / 3 := by linarith
  -- the data `X`
  obtain ⟨e, he, himg, hXe⟩ := hTX
  have hXK : X.K = K0 := by
    rw [← hT, ← himg, Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin]
  have hc1 : (1 : ℝ) ≤ c := by linarith
  have h8c : (1 : ℝ) ≤ 8 * c := by linarith
  have hLk : 0 ≤ L ^ κ := Real.rpow_nonneg hLpos.le _
  have hwX : ∀ i : Fin X.K, X.w i = L ^ κ * (8 * c) ^ ((e i : ℕ)) := fun i => (hXe i).2
  -- the band hypothesis of `Cof2Body`
  have hband : ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) := by
    intro i
    rw [(hXe i).1, (hXe i).2]
    rfl
  -- spacing
  have hspace : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j := by
    intro i j hij
    have hlt : i < j := by rw [Fin.lt_def]; omega
    have hlt' : (e i : ℕ) < (e j : ℕ) := he hlt
    rw [hwX i, hwX j]
    have hpow : (8 * c) ^ ((e i : ℕ) + 1) ≤ (8 * c) ^ ((e j : ℕ)) := pow_le_pow_right₀ h8c (by omega)
    calc 8 * c * (L ^ κ * (8 * c) ^ ((e i : ℕ))) = L ^ κ * (8 * c) ^ ((e i : ℕ) + 1) := by ring
      _ ≤ L ^ κ * (8 * c) ^ ((e j : ℕ)) := mul_le_mul_of_nonneg_left hpow hLk
  -- `Cflat log log y ≤ w_i`
  have hflat' : ∀ i : Fin X.K, Cflat * Real.log (Real.log y) ≤ X.w i := by
    intro i
    rw [hwX i]
    have h1 : Real.log (Real.log y) ≤ Real.log L := Real.log_le_log hlogypos hlogyL
    have h2 : (1 : ℝ) ≤ (8 * c) ^ ((e i : ℕ)) := one_le_pow₀ h8c
    calc Cflat * Real.log (Real.log y) ≤ Cflat * Real.log L := mul_le_mul_of_nonneg_left h1 hCflatpos.le
      _ ≤ L ^ κ := hflat
      _ = L ^ κ * 1 := by ring
      _ ≤ L ^ κ * (8 * c) ^ ((e i : ℕ)) := mul_le_mul_of_nonneg_left h2 hLk
  -- `c w_i ≤ (log y)^θ'`
  have hthy : L ^ θ ≤ Real.log y ^ θ' := by
    have h1 : (L / 3) ^ θ' ≤ Real.log y ^ θ' := Real.rpow_le_rpow hL3pos.le hlogy hθ'pos.le
    rw [Real.div_rpow hLpos.le (by norm_num)] at h1
    have h3 : 0 < (3 : ℝ) ^ θ' := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : L ^ θ ≤ L ^ θ' / (3 : ℝ) ^ θ' := by
      rw [le_div_iff₀ h3]; linarith
    linarith
  have hcw : ∀ i : Fin X.K, c * X.w i ≤ Real.log y ^ θ' := by
    intro i
    have h1 : c * MobPlan.bw x κ c (e i : ℕ) ≤ Real.log x ^ θ :=
      (hP.2.2.1 x κ θ c hx1 hc1 (e i : ℕ)).mp (e i).isLt
    rw [(hXe i).2]
    exact h1.trans hthy
  -- the range of `w` at the scale `y`
  have hw1' : Real.log y ^ B ≤ w := by
    rcases le_or_gt 0 B with hB0 | hB0
    · have h1 : Real.log y ^ B ≤ L ^ B := Real.rpow_le_rpow hlogypos.le hlogyL hB0
      rw [max_eq_left hB0] at hw1
      linarith
    · have h1 : Real.log y ^ B ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlogy1 hB0.le
      rw [max_eq_right hB0.le, Real.rpow_zero] at hw1
      linarith
  have hw2' : w ≤ Real.exp (Real.log y ^ (1 - κ)) := by
    have h1 : (L / 3) ^ (1 - κ) ≤ Real.log y ^ (1 - κ) :=
      Real.rpow_le_rpow hL3pos.le hlogy (by linarith)
    rw [Real.div_rpow hLpos.le (by norm_num)] at h1
    have h3 : 0 < (3 : ℝ) ^ (1 - κ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : L ^ (1 / 2 : ℝ) ≤ L ^ (1 - κ) / (3 : ℝ) ^ (1 - κ) := by
      rw [le_div_iff₀ h3]; linarith
    exact hw2.trans (Real.exp_le_exp.mpr (by linarith))
  -- `Cof2Body` at the scale `y`
  have hmain := hC y (by linarith) X hXK ξ γ w hband hspace hflat' hcw hξ hγ hw1' hw2'
  -- `(log y)^{-Asv} ≤ 3^{Asv} L^{-Asv}`
  have hpow : Real.log y ^ (-Asv) ≤ L ^ (-Asv) * (3 : ℝ) ^ Asv := by
    have h1 : Real.log y ^ (-Asv) ≤ (L / 3) ^ (-Asv) :=
      Real.rpow_le_rpow_of_nonpos hL3pos hlogy (by linarith)
    rw [Real.div_rpow hLpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3) Asv,
      div_inv_eq_mul] at h1
    exact h1
  have hyp0 : 0 ≤ Real.log y ^ (-Asv) := Real.rpow_nonneg hlogypos.le _
  calc _ ≤ C * y * Real.log y ^ (-Asv) := hmain
    _ ≤ max C 0 * y * Real.log y ^ (-Asv) := by
        apply mul_le_mul_of_nonneg_right _ hyp0
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hypos.le
    _ ≤ max C 0 * y * (L ^ (-Asv) * (3 : ℝ) ^ Asv) := by
        apply mul_le_mul_of_nonneg_left hpow
        exact mul_nonneg (le_max_right _ _) hypos.le
    _ = max C 0 * (3 : ℝ) ^ Asv * y * Real.log x ^ (-Asv) := by ring

/-- Step (2), closed form. -/
theorem markedTerm : WCPlan.MarkedTerm := markedTerm_of MobPins1034.main

end WCMarkedTerm1272
