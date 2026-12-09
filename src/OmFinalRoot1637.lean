import OmFinalPlan

/-!
# unit : the root of `OmFinal.MainFinal` from the frozen plan statements

Local Lean prework, NOT a gate submission. `OmFinalRoot1637.root` proves the frozen target `OmFinal.MainFinal`
(OmFinalDefs.lean, sha256 df39a71c91239b2b...) from seven frozen statements, in this order of hypotheses (the
order of a later `pg lean <MainFinal> --uses ...`):
`OmFinal.CombPin` (OmFinalDefs), `OmFinalPlan.F0`, `OmFinalPlan.F5`, `OmFinalPlan.F6`, `OmFinalPlan.F7`,
`OmFinalPlan.F8`, `OmFinalPlan.F9` (OmFinalPlan.lean, sha256 aa3d626587afce50..., unchanged).
No pack file is imported; the file imports `OmFinalPlan` only.

Route (`L = log x`, `y = log L`, `α = al k x`, `Q = Qf α`, `δ = dl a`, `P = y^(k-1)/(k-1)!`, `A = (x/L²) P`):
* `CombPin` turns the two marked bodies into `CombBody`, the third hypothesis of `F5`.
* Constants, all before `x`: `F5` at `(a, b)`: `B, C5, x5`; `F6` at `(a, b)`: `C6, x6`; `F7`: `C7, g`; `F8`: `C8, x8`;
 `F9` at `(a, b)`: `c9 > 0, x9`; `F0`: `0 ≤ Q ≤ 13/10` on `(0, 3]`, `0 < δ ≤ 1/10`.
* ONE `w = L^max(B,1)` (so `3 ≤ L ≤ w`, `L^B ≤ w`, `w ≤ exp(L^(1/2))` once `max(B,1) log L ≤ L^(1/2)`), and ONE
 `J = n + 1` with `2^n ≤ L³ < 2^(n+1)` (so `L³ ≤ 2^J ≤ 2L³`).
* `mainX = A G/Γ`, and `F6`'s main term divided by `L` is `A Gw/Γ`; so
 `|cnt − mainX| ≤ |cnt − SL/L| + |SL − SV|/L + |SV − M6|/L + A |Gw − G|/Γ`.
* With `U = x L^(−1−Q)` (`U ≤ mainX √(3y+1)/c9` by `F9`) and `T = L^(−2δ)`: the three power errors
 `x L^(−Q−2δ)/L = U T`, `x L^(−5/2)/L = U L^(Q−5/2) ≤ U T`, `x/L³ = U L^(Q−2) ≤ U T` (`Q ≤ 13/10`, `δ ≤ 1/10`);
 `A ≤ (6/g) mainX` (`G ≥ g`, `Γ ≤ 6`); `k/y² + 1/w ≤ (b+2)/y`; `|Gw − G| ≤ (C7/w) G`, `w ≥ L`.
* `core` is the bookkeeping: every error is at most `η mainX` with `η = min(ε/10, 1)`, total `10 η mainX ≤ ε mainX`.
* `ev_t`: the thresholds in `L`: `3 ≤ L`, `C7⁺/η ≤ L`, `y ≥ max(Y, 1)`, `3 log L + 1 ≤ ε1 L^(2δ)`, `log L ≤ η8 L`,
 `max(B,1) log L ≤ L^(1/2)`; then `x0 = max(x5, x6, x8, x9, exp T0)`.
-/

open Finset Filter

namespace OmFinalRoot1637

/-! ## The bookkeeping, as an inequality between reals -/

theorem core {m A G Γ Gw g cnt SLL SVL M6L e5 e6 e8 F yL w C5 C6 C7 C8 Z η ε : ℝ}
    (hA : 0 ≤ A) (hg : 0 < g) (hgG : g ≤ G) (hΓ0 : 0 < Γ) (hΓ6 : Γ ≤ 6)
    (hm : m = A * (G / Γ)) (hM6 : M6L = A * (Gw / Γ))
    (hSLL : 0 ≤ SLL) (hyL : 0 ≤ yL) (hF : 0 ≤ F)
    (h8 : |cnt - SLL| ≤ C8 * yL * SLL + C8 * e8)
    (h5 : |SLL - SVL| ≤ C5 * e5)
    (h6 : |SVL - M6L| ≤ C6 * A * F + C6 * e6)
    (h7 : |Gw - G| ≤ C7 / w * G)
    (he5 : 0 ≤ e5) (he6 : 0 ≤ e6) (he8 : 0 ≤ e8)
    (he5Z : e5 ≤ m * Z) (he6Z : e6 ≤ m * Z) (he8Z : e8 ≤ m * Z)
    (hZ5 : max C5 0 * Z ≤ η) (hZ6 : max C6 0 * Z ≤ η) (hZ8 : max C8 0 * Z ≤ η)
    (hF6 : max C6 0 * (6 / g) * F ≤ η) (hw7 : C7 / w ≤ η) (hyL8 : max C8 0 * yL ≤ η)
    (hη1 : η ≤ 1) (hηε : 10 * η ≤ ε) :
    |cnt - m| ≤ ε * m := by
  have hG : 0 < G := lt_of_lt_of_le hg hgG
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hη0 : 0 ≤ η := le_trans (mul_nonneg (le_max_right _ _) hyL) hyL8
  -- `A ≤ (6/g) m`
  have hAm : A ≤ 6 / g * m := by
    have h1 : A * g ≤ A * G := mul_le_mul_of_nonneg_left hgG hA
    have h2 : A * G = m * Γ := by rw [hm]; field_simp
    have h3 : m * Γ ≤ m * 6 := mul_le_mul_of_nonneg_left hΓ6 hm0
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    linarith
  -- the cutoff of the product
  have hd7 : |M6L - m| ≤ η * m := by
    have e : M6L - m = A * (Gw - G) / Γ := by rw [hM6, hm]; field_simp
    rw [e, abs_div, abs_mul, abs_of_nonneg hA, abs_of_pos hΓ0]
    calc A * |Gw - G| / Γ ≤ A * (C7 / w * G) / Γ := by
          apply div_le_div_of_nonneg_right _ hΓ0.le
          exact mul_le_mul_of_nonneg_left h7 hA
      _ = C7 / w * m := by rw [hm]; ring
      _ ≤ η * m := mul_le_mul_of_nonneg_right hw7 hm0
  -- (eq:omegacompare)
  have hd5 : |SLL - SVL| ≤ η * m := by
    calc |SLL - SVL| ≤ C5 * e5 := h5
      _ ≤ max C5 0 * e5 := mul_le_mul_of_nonneg_right (le_max_left _ _) he5
      _ ≤ max C5 0 * (m * Z) := mul_le_mul_of_nonneg_left he5Z (le_max_right _ _)
      _ = (max C5 0 * Z) * m := by ring
      _ ≤ η * m := mul_le_mul_of_nonneg_right hZ5 hm0
  -- the model sum
  have hd6 : |SVL - M6L| ≤ 2 * η * m := by
    have t1 : C6 * A * F ≤ η * m := by
      calc C6 * A * F ≤ max C6 0 * A * F := by
            apply mul_le_mul_of_nonneg_right _ hF
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hA
        _ ≤ max C6 0 * (6 / g * m) * F := by
            apply mul_le_mul_of_nonneg_right _ hF
            exact mul_le_mul_of_nonneg_left hAm (le_max_right _ _)
        _ = (max C6 0 * (6 / g) * F) * m := by ring
        _ ≤ η * m := mul_le_mul_of_nonneg_right hF6 hm0
    have t2 : C6 * e6 ≤ η * m := by
      calc C6 * e6 ≤ max C6 0 * e6 := mul_le_mul_of_nonneg_right (le_max_left _ _) he6
        _ ≤ max C6 0 * (m * Z) := mul_le_mul_of_nonneg_left he6Z (le_max_right _ _)
        _ = (max C6 0 * Z) * m := by ring
        _ ≤ η * m := mul_le_mul_of_nonneg_right hZ6 hm0
    linarith
  have hSm : |SLL - m| ≤ 4 * η * m := by
    have i1 := abs_sub_le SLL SVL m
    have i2 := abs_sub_le SVL M6L m
    linarith
  have hSLLle : SLL ≤ 5 * m := by
    have i1 := le_abs_self (SLL - m)
    have i2 : η * m ≤ 1 * m := mul_le_mul_of_nonneg_right hη1 hm0
    linarith
  -- removal of `log p`
  have hd8 : |cnt - SLL| ≤ 6 * η * m := by
    have t1 : C8 * yL * SLL ≤ 5 * η * m := by
      calc C8 * yL * SLL ≤ max C8 0 * yL * SLL := by
            apply mul_le_mul_of_nonneg_right _ hSLL
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hyL
        _ ≤ η * SLL := mul_le_mul_of_nonneg_right hyL8 hSLL
        _ ≤ η * (5 * m) := mul_le_mul_of_nonneg_left hSLLle hη0
        _ = 5 * η * m := by ring
    have t2 : C8 * e8 ≤ η * m := by
      calc C8 * e8 ≤ max C8 0 * e8 := mul_le_mul_of_nonneg_right (le_max_left _ _) he8
        _ ≤ max C8 0 * (m * Z) := mul_le_mul_of_nonneg_left he8Z (le_max_right _ _)
        _ = (max C8 0 * Z) * m := by ring
        _ ≤ η * m := mul_le_mul_of_nonneg_right hZ8 hm0
    linarith
  calc |cnt - m| ≤ |cnt - SLL| + |SLL - m| := abs_sub_le cnt SLL m
    _ ≤ 6 * η * m + 4 * η * m := add_le_add hd8 hSm
    _ = (10 * η) * m := by ring
    _ ≤ ε * m := mul_le_mul_of_nonneg_right hηε hm0

/-! ## The thresholds in `L` -/

theorem ev_t (δ ε1 m Y M7 η8 : ℝ) (hδ : 0 < δ) (hε1 : 0 < ε1) (hm : 0 < m) (hη8 : 0 < η8) :
    ∃ T0 : ℝ, ∀ t : ℝ, T0 ≤ t → 3 ≤ t ∧ M7 ≤ t ∧ Y ≤ Real.log t ∧ 1 ≤ Real.log t ∧
      3 * Real.log t + 1 ≤ ε1 * t ^ (2 * δ) ∧ Real.log t ≤ η8 * t ∧
      m * Real.log t ≤ t ^ (1 / 2 : ℝ) := by
  have h2δ : 0 < 2 * δ := by linarith
  have e1 : ∀ᶠ t : ℝ in atTop, Real.log t ≤ (ε1 / 6) * t ^ (2 * δ) := by
    have h := (isLittleO_log_rpow_atTop h2δ).bound (by positivity : (0 : ℝ) < ε1 / 6)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at ht
    exact ht
  have e2 : ∀ᶠ t : ℝ in atTop, 2 / ε1 ≤ t ^ (2 * δ) :=
    (tendsto_rpow_atTop h2δ).eventually_ge_atTop _
  have e3 : ∀ᶠ t : ℝ in atTop, Real.log t ≤ η8 * t := by
    have h := Real.isLittleO_log_id_atTop.bound hη8
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1), id,
      abs_of_nonneg (by linarith)] at ht
    exact ht
  have e4 : ∀ᶠ t : ℝ in atTop, Real.log t ≤ (1 / m) * t ^ (1 / 2 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by positivity : (0 : ℝ) < 1 / m)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at ht
    exact ht
  have e5 : ∀ᶠ t : ℝ in atTop, max Y 1 ≤ Real.log t := Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp
    ((((((e1.and e2).and e3).and e4).and e5).and (eventually_ge_atTop (3 : ℝ))).and
      (eventually_ge_atTop M7))
  refine ⟨T0, fun t ht => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hT0 t ht
  refine ⟨h6, h7, le_trans (le_max_left _ _) h5, le_trans (le_max_right _ _) h5, ?_, h3, ?_⟩
  · have i1 : 1 ≤ ε1 / 2 * t ^ (2 * δ) := by
      have i2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ε1 / 2)
      have i3 : ε1 / 2 * (2 / ε1) = 1 := by field_simp
      linarith
    linarith
  · have i1 := mul_le_mul_of_nonneg_left h4 hm.le
    have i2 : m * (1 / m * t ^ (1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by field_simp
    linarith

/-! ## Small facts -/

/-- `√u ≤ u` for `u ≥ 1`. -/
theorem sqrt_le_self' {u : ℝ} (hu : 1 ≤ u) : Real.sqrt u ≤ u := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- `SL ≥ 0`. -/
theorem SL_nonneg (x : ℝ) (J k : ℕ) : 0 ≤ OmFinalPlan.SL x J k := by
  unfold OmFinalPlan.SL
  apply Finset.sum_nonneg
  intro n _
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_refl 0

/-! ## One `w`, one `J` -/

theorem step_w {L m B : ℝ} (hL3 : 3 ≤ L) (hm1 : 1 ≤ m) (hBm : B ≤ m)
    (hwexp : m * Real.log L ≤ L ^ (1 / 2 : ℝ)) :
    L ≤ L ^ m ∧ 3 ≤ L ^ m ∧ L ^ B ≤ L ^ m ∧ L ^ m ≤ Real.exp (L ^ (1 / 2 : ℝ)) := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hwL : L ≤ L ^ m := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ L ^ m := Real.rpow_le_rpow_of_exponent_le hL1 hm1
  refine ⟨hwL, le_trans hL3 hwL, Real.rpow_le_rpow_of_exponent_le hL1 hBm, ?_⟩
  rw [Real.rpow_def_of_pos hL0]
  apply Real.exp_le_exp.mpr
  linarith

theorem step_J {L : ℝ} (hL1 : 1 ≤ L) : ∃ J : ℕ, L ^ 3 ≤ (2 : ℝ) ^ J ∧ (2 : ℝ) ^ J ≤ 2 * L ^ 3 := by
  obtain ⟨n, hn1, hn2⟩ :=
    exists_nat_pow_near (one_le_pow₀ hL1 : (1 : ℝ) ≤ L ^ 3) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, hn2.le, ?_⟩
  rw [pow_succ]; linarith

/-! ## The powers of `L` -/

theorem pow5 (x L Q δ : ℝ) (hL0 : 0 < L) :
    x * L ^ (-Q - 2 * δ) / L = x * L ^ (-1 - Q) * L ^ (-(2 * δ)) := by
  have e : L ^ (-Q - 2 * δ) = L ^ (-1 - Q) * L ^ (-(2 * δ)) * L := by
    have h : -Q - 2 * δ = ((-1 - Q) + (-(2 * δ))) + 1 := by ring
    rw [h, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
  have hL : L ≠ 0 := hL0.ne'
  rw [e]; field_simp

theorem pow6 (x L Q : ℝ) (hL0 : 0 < L) :
    x * L ^ (-(5 / 2 : ℝ)) / L = x * L ^ (-1 - Q) * L ^ (Q - 5 / 2) := by
  have e : L ^ (-(5 / 2 : ℝ)) = L ^ (-1 - Q) * L ^ (Q - 5 / 2) * L := by
    have h : (-(5 / 2 : ℝ)) = ((-1 - Q) + (Q - 5 / 2)) + 1 := by ring
    rw [h, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
  have hL : L ≠ 0 := hL0.ne'
  rw [e]; field_simp

theorem pow8 (x L Q : ℝ) (hL0 : 0 < L) :
    x / L ^ 3 = x * L ^ (-1 - Q) * L ^ (Q - 2) := by
  have e : L ^ (-1 - Q) * L ^ (Q - 2) = (L ^ 3)⁻¹ := by
    rw [← Real.rpow_add hL0]
    have h : (-1 - Q) + (Q - 2) = -((3 : ℕ) : ℝ) := by push_cast; ring
    rw [h, Real.rpow_neg hL0.le, Real.rpow_natCast]
  rw [mul_assoc, e, div_eq_mul_inv]

/-! ## The small quantities -/

theorem bound_Z {L y c9 ε1 δ : ℝ} (hL0 : 0 < L) (hy0 : 0 ≤ y) (hc9 : 0 < c9)
    (hSm : 3 * y + 1 ≤ ε1 * L ^ (2 * δ)) :
    Real.sqrt (3 * y + 1) * L ^ (-(2 * δ)) / c9 ≤ ε1 / c9 := by
  have hT : 0 ≤ L ^ (-(2 * δ)) := Real.rpow_nonneg hL0.le _
  have i1 : Real.sqrt (3 * y + 1) ≤ 3 * y + 1 := sqrt_le_self' (by linarith)
  have i2 : L ^ (2 * δ) * L ^ (-(2 * δ)) = 1 := by
    rw [← Real.rpow_add hL0]; simp
  have i3 : Real.sqrt (3 * y + 1) * L ^ (-(2 * δ)) ≤ ε1 := by
    calc Real.sqrt (3 * y + 1) * L ^ (-(2 * δ)) ≤ (3 * y + 1) * L ^ (-(2 * δ)) :=
          mul_le_mul_of_nonneg_right i1 hT
      _ ≤ (ε1 * L ^ (2 * δ)) * L ^ (-(2 * δ)) := mul_le_mul_of_nonneg_right hSm hT
      _ = ε1 := by rw [mul_assoc, i2, mul_one]
  exact div_le_div_of_nonneg_right i3 hc9.le

theorem bound_CZ {C K Z η : ℝ} (hK : 0 < K) (hC : max C 0 ≤ K) (hη : 0 ≤ η) (hZ : Z ≤ η / K) :
    max C 0 * Z ≤ η := by
  calc max C 0 * Z ≤ max C 0 * (η / K) := mul_le_mul_of_nonneg_left hZ (le_max_right _ _)
    _ = η * (max C 0 / K) := by ring
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one hK).mpr hC) hη
    _ = η := mul_one η

theorem bound_F {k y w b : ℝ} (hy1 : 1 ≤ y) (hyw : y ≤ w) (hk : k ≤ b * y + 1) :
    k / y ^ 2 + 1 / w ≤ (b + 2) / y := by
  have hy0 : 0 < y := by linarith
  have i1 : k / y ^ 2 ≤ (b + 1) / y := by
    rw [div_le_div_iff₀ (by positivity) hy0]
    have h1 : k * y ≤ (b * y + 1) * y := mul_le_mul_of_nonneg_right hk hy0.le
    have h2 : y * 1 ≤ y * y := mul_le_mul_of_nonneg_left hy1 hy0.le
    nlinarith
  have i2 : 1 / w ≤ 1 / y := one_div_le_one_div_of_le hy0 hyw
  have i3 : (b + 1) / y + 1 / y = (b + 2) / y := by ring
  linarith

theorem bound_F6 {C6 g η b y F : ℝ} (hg : 0 < g) (hη : 0 < η) (hy0 : 0 < y)
    (hF : F ≤ (b + 2) / y) (hyY : max C6 0 * 6 * (b + 2) / (g * η) ≤ y) :
    max C6 0 * (6 / g) * F ≤ η := by
  have hC : 0 ≤ max C6 0 := le_max_right _ _
  have h1 : max C6 0 * 6 * (b + 2) ≤ y * (g * η) := (div_le_iff₀ (by positivity)).mp hyY
  calc max C6 0 * (6 / g) * F ≤ max C6 0 * (6 / g) * ((b + 2) / y) :=
        mul_le_mul_of_nonneg_left hF (by positivity)
    _ = (max C6 0 * 6 * (b + 2)) / (g * y) := by ring
    _ ≤ η := by
        rw [div_le_iff₀ (by positivity)]
        linarith

theorem bound_w7 {C7 w L η : ℝ} (hη : 0 < η) (hL0 : 0 < L) (hwL : L ≤ w)
    (hLM7 : max C7 0 / η ≤ L) : C7 / w ≤ η := by
  have hw0 : 0 < w := lt_of_lt_of_le hL0 hwL
  have i1 : C7 / w ≤ max C7 0 / w := div_le_div_of_nonneg_right (le_max_left _ _) hw0.le
  have i2 : max C7 0 / w ≤ max C7 0 / L := div_le_div_of_nonneg_left (le_max_right _ _) hL0 hwL
  have i3 : max C7 0 / L ≤ η := by
    rw [div_le_iff₀ hL0]
    have h := (div_le_iff₀ hη).mp hLM7
    linarith
  linarith

theorem bound_yL8 {C8 y L η : ℝ} (hη : 0 < η) (hL0 : 0 < L) (hy8 : y ≤ η / (max C8 0 + 1) * L) :
    max C8 0 * (y / L) ≤ η := by
  have hC : 0 ≤ max C8 0 := le_max_right _ _
  have hC1 : 0 < max C8 0 + 1 := by linarith
  have i1 : y / L ≤ η / (max C8 0 + 1) := (div_le_iff₀ hL0).mpr hy8
  calc max C8 0 * (y / L) ≤ max C8 0 * (η / (max C8 0 + 1)) := mul_le_mul_of_nonneg_left i1 hC
    _ = η * (max C8 0 / (max C8 0 + 1)) := by ring
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one hC1).mpr (by linarith)) hη.le
    _ = η := mul_one η

/-! ## One `x`, one `k`: the seven estimates give the relative error `ε` -/

theorem final_step {a b ε C5 C6 C7 C8 c9 g x w : ℝ} {k J : ℕ}
    (hg : 0 < g) (hc9 : 0 < c9)
    (hδ0 : 0 < OmFinalPlan.dl a) (hδ1 : OmFinalPlan.dl a ≤ 1 / 10)
    (hη0 : 0 < min (ε / 10) 1) (hη1 : min (ε / 10) 1 ≤ 1) (hηε : 10 * min (ε / 10) 1 ≤ ε)
    (hxpos : 0 < x) (hL1 : 1 ≤ Real.log x) (hy1 : 1 ≤ Real.log (Real.log x))
    (hyL : Real.log (Real.log x) ≤ Real.log x) (hwL : Real.log x ≤ w)
    (hk : (k : ℝ) ≤ b * Real.log (Real.log x) + 1)
    (hQ1 : OmFinalPlan.Qf (OmFinalPlan.al k x) ≤ 13 / 10)
    (hgG : g ≤ OmFinal.G (OmFinalPlan.al k x))
    (hΓ0 : 0 < Real.Gamma (1 + OmFinalPlan.al k x)) (hΓ6 : Real.Gamma (1 + OmFinalPlan.al k x) ≤ 6)
    (hSm : 3 * Real.log (Real.log x) + 1 ≤
      c9 * min (ε / 10) 1 / (max C5 0 + max C6 0 + max C8 0 + 1) * Real.log x ^ (2 * OmFinalPlan.dl a))
    (hyY : max C6 0 * 6 * (b + 2) / (g * min (ε / 10) 1) ≤ Real.log (Real.log x))
    (hLM7 : max C7 0 / min (ε / 10) 1 ≤ Real.log x)
    (hy8 : Real.log (Real.log x) ≤ min (ε / 10) 1 / (max C8 0 + 1) * Real.log x)
    (E5 : |OmFinalPlan.SL x J k - OmFinalPlan.SV x w J k| ≤
      C5 * x * Real.log x ^ (-OmFinalPlan.Qf (OmFinalPlan.al k x) - 2 * OmFinalPlan.dl a))
    (E6 : |OmFinalPlan.SV x w J k -
        x / Real.log x * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (OmegaSD.Gw w (OmFinalPlan.al k x) / Real.Gamma (1 + OmFinalPlan.al k x))| ≤
      C6 * (x / Real.log x) * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          ((k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w) +
        C6 * x * Real.log x ^ (-(5 / 2 : ℝ)))
    (E7 : |OmegaSD.Gw w (OmFinalPlan.al k x) - OmFinal.G (OmFinalPlan.al k x)| ≤
      C7 / w * OmFinal.G (OmFinalPlan.al k x))
    (E8 : |(OmFinal.cnt k x : ℝ) - OmFinalPlan.SL x J k / Real.log x| ≤
      C8 * (Real.log (Real.log x) / Real.log x) * (OmFinalPlan.SL x J k / Real.log x) +
        C8 * x / Real.log x ^ 3)
    (E9 : c9 * x * Real.log x ^ (-1 - OmFinalPlan.Qf (OmFinalPlan.al k x)) /
        Real.sqrt (3 * Real.log (Real.log x) + 1) ≤ OmFinal.mainX k x) :
    |(OmFinal.cnt k x : ℝ) - OmFinal.mainX k x| ≤ ε * OmFinal.mainX k x := by
  have hL0 : 0 < Real.log x := by linarith
  have hy0 : 0 < Real.log (Real.log x) := by linarith
  have hK : 0 < max C5 0 + max C6 0 + max C8 0 + 1 := by
    have := le_max_right C5 0; have := le_max_right C6 0; have := le_max_right C8 0; linarith
  have hS0 : 0 < Real.sqrt (3 * Real.log (Real.log x) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hT0 : 0 ≤ Real.log x ^ (-(2 * OmFinalPlan.dl a)) := Real.rpow_nonneg hL0.le _
  have hU0 : 0 ≤ x * Real.log x ^ (-1 - OmFinalPlan.Qf (OmFinalPlan.al k x)) :=
    mul_nonneg hxpos.le (Real.rpow_nonneg hL0.le _)
  -- `U ≤ mainX √(3y+1)/c9` (F9)
  have hUm : x * Real.log x ^ (-1 - OmFinalPlan.Qf (OmFinalPlan.al k x)) ≤
      OmFinal.mainX k x * (Real.sqrt (3 * Real.log (Real.log x) + 1) / c9) := by
    have h := (div_le_iff₀ hS0).mp E9
    rw [mul_div_assoc', le_div_iff₀ hc9]
    linarith
  -- `U T ≤ mainX Z`
  have hUT : x * Real.log x ^ (-1 - OmFinalPlan.Qf (OmFinalPlan.al k x)) *
      Real.log x ^ (-(2 * OmFinalPlan.dl a)) ≤ OmFinal.mainX k x *
        (Real.sqrt (3 * Real.log (Real.log x) + 1) * Real.log x ^ (-(2 * OmFinalPlan.dl a)) / c9) := by
    have h := mul_le_mul_of_nonneg_right hUm hT0
    calc _ ≤ _ := h
      _ = _ := by ring
  -- `Z ≤ η/K`
  have hZ : Real.sqrt (3 * Real.log (Real.log x) + 1) * Real.log x ^ (-(2 * OmFinalPlan.dl a)) / c9 ≤
      min (ε / 10) 1 / (max C5 0 + max C6 0 + max C8 0 + 1) := by
    have h := bound_Z hL0 hy0.le hc9 hSm
    calc _ ≤ _ := h
      _ = _ := by field_simp
  have hF := bound_F hy1 (le_trans hyL hwL) hk
  have hle6 : Real.log x ^ (OmFinalPlan.Qf (OmFinalPlan.al k x) - 5 / 2) ≤
      Real.log x ^ (-(2 * OmFinalPlan.dl a)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hle8 : Real.log x ^ (OmFinalPlan.Qf (OmFinalPlan.al k x) - 2) ≤
      Real.log x ^ (-(2 * OmFinalPlan.dl a)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hC5 : max C5 0 ≤ max C5 0 + max C6 0 + max C8 0 + 1 := by
    have := le_max_right C6 0; have := le_max_right C8 0; linarith
  have hC6 : max C6 0 ≤ max C5 0 + max C6 0 + max C8 0 + 1 := by
    have := le_max_right C5 0; have := le_max_right C8 0; linarith
  have hC8 : max C8 0 ≤ max C5 0 + max C6 0 + max C8 0 + 1 := by
    have := le_max_right C5 0; have := le_max_right C6 0; linarith
  refine core (A := x / Real.log x ^ 2 * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)))
    (G := OmFinal.G (OmFinalPlan.al k x)) (Γ := Real.Gamma (1 + OmFinalPlan.al k x))
    (Gw := OmegaSD.Gw w (OmFinalPlan.al k x)) (g := g)
    (SLL := OmFinalPlan.SL x J k / Real.log x)
    (SVL := OmFinalPlan.SV x w J k / Real.log x)
    (M6L := x / Real.log x * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
      (OmegaSD.Gw w (OmFinalPlan.al k x) / Real.Gamma (1 + OmFinalPlan.al k x)) / Real.log x)
    (e5 := x * Real.log x ^ (-OmFinalPlan.Qf (OmFinalPlan.al k x) - 2 * OmFinalPlan.dl a) / Real.log x)
    (e6 := x * Real.log x ^ (-(5 / 2 : ℝ)) / Real.log x) (e8 := x / Real.log x ^ 3)
    (F := (k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w)
    (yL := Real.log (Real.log x) / Real.log x) (w := w)
    (C5 := C5) (C6 := C6) (C7 := C7) (C8 := C8)
    (Z := Real.sqrt (3 * Real.log (Real.log x) + 1) * Real.log x ^ (-(2 * OmFinalPlan.dl a)) / c9)
    (η := min (ε / 10) 1)
    (by positivity) hg hgG hΓ0 hΓ6 ?_ ?_ (div_nonneg (SL_nonneg _ _ _) hL0.le)
    (div_nonneg hy0.le hL0.le) ?_ ?_ ?_ ?_ E7 (by positivity) (by positivity) (by positivity)
    ?_ ?_ ?_ (bound_CZ hK hC5 hη0.le hZ) (bound_CZ hK hC6 hη0.le hZ) (bound_CZ hK hC8 hη0.le hZ)
    (bound_F6 hg hη0 hy0 hF hyY) (bound_w7 hη0 hL0 hwL hLM7) (bound_yL8 hη0 hL0 hy8) hη1 hηε
  · -- `mainX = A G/Γ`
    unfold OmFinal.mainX OmFinal.shape OmFinalPlan.al
    ring
  · -- `M6/L = A Gw/Γ`
    have hL : Real.log x ≠ 0 := hL0.ne'
    field_simp
  · -- `F ≥ 0`
    have hw0 : 0 < w := by linarith
    positivity
  · -- removal of `log p`
    calc _ ≤ _ := E8
      _ = _ := by ring
  · -- (eq:omegacompare), divided by `L`
    rw [← sub_div, abs_div, abs_of_pos hL0]
    calc _ ≤ C5 * x * Real.log x ^ (-OmFinalPlan.Qf (OmFinalPlan.al k x) - 2 * OmFinalPlan.dl a) /
          Real.log x := div_le_div_of_nonneg_right E5 hL0.le
      _ = _ := by ring
  · -- the model sum, divided by `L`
    rw [← sub_div, abs_div, abs_of_pos hL0]
    have hL : Real.log x ≠ 0 := hL0.ne'
    calc _ ≤ (C6 * (x / Real.log x) * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            ((k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w) +
          C6 * x * Real.log x ^ (-(5 / 2 : ℝ))) / Real.log x := div_le_div_of_nonneg_right E6 hL0.le
      _ = _ := by field_simp
  · -- `x L^(−Q−2δ)/L = U T ≤ mainX Z`
    rw [pow5 x (Real.log x) _ _ hL0]; exact hUT
  · -- `x L^(−5/2)/L ≤ U T ≤ mainX Z`
    rw [pow6 x (Real.log x) (OmFinalPlan.Qf (OmFinalPlan.al k x)) hL0]
    exact le_trans (mul_le_mul_of_nonneg_left hle6 hU0) hUT
  · -- `x/L³ ≤ U T ≤ mainX Z`
    rw [pow8 x (Real.log x) (OmFinalPlan.Qf (OmFinalPlan.al k x)) hL0]
    exact le_trans (mul_le_mul_of_nonneg_left hle8 hU0) hUT

/-! ## The root -/

theorem root (hc : OmFinal.CombPin) (h0 : OmFinalPlan.F0) (h5 : OmFinalPlan.F5) (h6 : OmFinalPlan.F6)
    (h7 : OmFinalPlan.F7) (h8 : OmFinalPlan.F8) (h9 : OmFinalPlan.F9) : OmFinal.MainFinal := by
  intro hR h1 h2 hSD hV hPB a b ε ha hab hb hε
  -- constants, in the route's order, all before `x`
  obtain ⟨B, C5, x5, hF5⟩ := h5 hR hV (hc h1 h2) a b ha hab hb
  obtain ⟨C6, x6, hF6⟩ := h6 hSD hPB a b ha hab hb
  obtain ⟨⟨C7, g, hg, hF7⟩, hGam⟩ := h7
  obtain ⟨C8, x8, hF8⟩ := h8
  obtain ⟨c9, x9, hc9, hF9⟩ := h9 a b ha hab hb
  obtain ⟨-, hQ, hdl⟩ := h0
  obtain ⟨hδ0, hδ1⟩ := hdl a ha
  have hη0 : 0 < min (ε / 10) 1 := lt_min (by linarith) one_pos
  have hη1 : min (ε / 10) 1 ≤ 1 := min_le_right _ _
  have hηε : 10 * min (ε / 10) 1 ≤ ε := by have := min_le_left (ε / 10) 1; linarith
  have hK : 0 < max C5 0 + max C6 0 + max C8 0 + 1 := by
    have := le_max_right C5 0; have := le_max_right C6 0; have := le_max_right C8 0; linarith
  have hC8p : 0 < max C8 0 + 1 := by have := le_max_right C8 0; linarith
  have hm0 : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right B 1)
  -- the thresholds in `L`
  obtain ⟨T0, hT0⟩ := ev_t (OmFinalPlan.dl a)
    (c9 * min (ε / 10) 1 / (max C5 0 + max C6 0 + max C8 0 + 1)) (max B 1)
    (max C6 0 * 6 * (b + 2) / (g * min (ε / 10) 1)) (max C7 0 / min (ε / 10) 1)
    (min (ε / 10) 1 / (max C8 0 + 1)) hδ0 (by positivity) hm0 (by positivity)
  refine ⟨max (max x5 x6) (max (max x8 x9) (Real.exp T0)), ?_⟩
  intro x hx k hk1 hk2
  have hx5 : x5 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx6 : x6 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx8 : x8 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx9 : x9 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hxe : Real.exp T0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hLT : T0 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos T0) hxe
    rwa [Real.log_exp] at this
  obtain ⟨hL3, hLM7, hyY, hy1, hSm, hy8, hwexp⟩ := hT0 (Real.log x) hLT
  have hL0 : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hy0 : 0 < Real.log (Real.log x) := by linarith
  have hyL : Real.log (Real.log x) ≤ Real.log x := by
    have := Real.log_le_sub_one_of_pos hL0; linarith
  -- ONE `w = L^max(B,1)` and ONE `J`
  obtain ⟨hwL, hw3, hwB, hwE⟩ := step_w hL3 (le_max_right B 1) (le_max_left B 1) hwexp
  obtain ⟨J, hJ1, hJ2⟩ := step_J hL1
  -- `α`
  have hα1 : a ≤ OmFinalPlan.al k x := hk1
  have hα2 : OmFinalPlan.al k x ≤ b := hk2
  have hαpos : 0 < OmFinalPlan.al k x := lt_of_lt_of_le ha hα1
  have hα3 : OmFinalPlan.al k x < 3 := lt_of_le_of_lt hα2 hb
  obtain ⟨-, hQ1⟩ := hQ (OmFinalPlan.al k x) hαpos hα3.le
  obtain ⟨hgG, hGw⟩ := hF7 (OmFinalPlan.al k x) hαpos.le hα3
  obtain ⟨hΓ0, hΓ6⟩ := hGam (OmFinalPlan.al k x) hαpos.le hα3.le
  have hk : (k : ℝ) ≤ b * Real.log (Real.log x) + 1 := by
    have h' : ((k : ℝ) - 1) / Real.log (Real.log x) ≤ b := hk2
    rw [div_le_iff₀ hy0] at h'
    linarith
  exact final_step hg hc9 hδ0 hδ1 hη0 hη1 hηε hxpos hL1 hy1 hyL hwL hk hQ1 hgG hΓ0 hΓ6 hSm hyY
    hLM7 hy8 (hF5 x hx5 _ hw3 hwB hwE J hJ1 hJ2 k hα1 hα2) (hF6 x hx6 _ hw3 hwE J hJ1 k hα1 hα2)
    (hGw _ hw3) (hF8 x hx8 J hJ1 hJ2 k) (hF9 x hx9 k hα1 hα2)

end OmFinalRoot1637

