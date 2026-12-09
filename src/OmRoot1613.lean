import OmModelPlan
import MobPlan

/-!
# unit : the root (C6) of the target `OmModel.MainMarkedModel`

Local Lean prework, not a gate submission. `OmRoot1613.mainMarkedModel_of` derives the frozen target
`OmModel.MainMarkedModel` (OmModelDefs.lean, sha256 07f3140653f88dd3...) from seven frozen statements, in this
order of hypotheses (the order of a later `pg lean <target> --uses ...`):
`OmPlan.OmMarkedModel` ((C5); OmModelPlan.lean, sha256 12bf376c8511f52f...), `MobPlan.AmpBridge`,
`MobPlan.BandProduct` (both MobPlan.lean, sha256 bdad8c25...), `SqModel.VwBounds` (SqModelDefs),
`OmModel.MainOmTwist`, `OmModel.ZOmMultD`, `OmModel.ShiftPin` (OmModelDefs). No pack file is imported.
Mirror of `SqMarkedRange1437.markedRange_of` (pack sqmodel) with `K0` bands, `z^Ω` and uniformity in `z`.

Route (`N = n + 2`, `L = log x`, `I = (⌊y⌋, ⌊2y⌋]`, `J = {n ∈ I : n odd}`, `PS` = the `K0`-sets of bands):
* `MainOmTwist` applied to `Sq.PsiBody` gives `OmModel.OmTwistBody`, the last hypothesis of (C5).
* `AmpBridge` (i) at `K = K0`: `1_{ϖ(N) ≥ K0} = ∑_{T ∈ PS} F_T(N)`; (v): each `T` is carried by some `X`.
* `AmpBridge` (ii) for `f = z^Ω` (`Mob.MultD` from `ZOmMultD`): `z^Ω(N) F_T(N) = 𝔉_T(N)` unless a prime of a
 band of `T` divides `N` twice; (iii) (with `|z^Ω| ≤ 1`): `|𝔉_T| ≤ 1` and `F_T ∈ {0, 1}`, so
 `|z^Ω F_T − 𝔉_T| ≤ 2` always.
* the weights: `0 ≤ Λ_w ≤ c(w)`, `0 ≤ v_w ≤ c(w)` (`VwBounds`), `c(w) ≤ C log w ≤ |C| L` (`PrimeBounds`, `w ≥ 3`).
* `AmpBridge` (iv) at `a = 1`, `b = 2`: the exceptional `n ∈ I` number at most `2(y + 1) e^{−L^κ} + e^{L^θ}`.
* (C5) at `Asv = A + 1` for each `T ∈ PS` (`T.card = K0`): `≤ K1 y L^{−A−1}`, `K1, x1` before `z`.
 `ShiftPin` turns `((n:ℤ)+2).toNat` into `n + 2` and the filter `Coprime n (M0 1 2)` into `Odd n`; `Sn` at
 `𝔞 = 1`, `ν = 2` is the sum of `Λ_w(n) 𝔉_T(n + 2)` over `I`.
* `BandProduct` at `K = K0`, `ε = 1`: `#PS = C(N_*, K0) ≤ (N_* + 1)^{K0} ≤ L`.
* `B1 = 1` (`L^1 ≤ w` is the range of (C5)).
Constant `K = |K1| + 20 |C|`; `x0` makes `x > 1`, `L ≥ 16`, `1 ≤ x^{1/2}/2`, `L^{A+2} e^{−L^κ} ≤ 1` and
`2 L^{A+2} e^{L^θ} ≤ e^{L/2}` (`θ < 1/2`). `B1, K, x0` are chosen before `z` and `w`.
-/

open Finset
open Classical

namespace OmRoot1613

/-! ## `Λ_w`, `c(w)` -/

theorem cZ_nonneg (hVB : SqModel.VwBounds) (w : ℝ) : 0 ≤ Rough.cZ w :=
  le_trans (hVB 2 w 0).1 (hVB 2 w 0).2

theorem Lw_nonneg {w : ℝ} (hc : 0 ≤ Rough.cZ w) (n : ℕ) : 0 ≤ Cof2.Lw w n := by
  unfold Cof2.Lw ArcsMS.RZ
  split_ifs <;> simp [hc]

theorem Lw_le {w : ℝ} (hc : 0 ≤ Rough.cZ w) (n : ℕ) : Cof2.Lw w n ≤ Rough.cZ w := by
  unfold Cof2.Lw ArcsMS.RZ
  split_ifs <;> simp [hc]

/-- `c(w) ≤ C log w` for `w ≥ 3`, from the second part of `Cof2Plan.PrimeBounds`. -/
theorem cZ_le_log (hPB : Cof2Plan.PrimeBounds) :
    ∃ C : ℝ, ∀ w : ℝ, 3 ≤ w → Rough.cZ w ≤ C * Real.log w := by
  obtain ⟨C, hC⟩ := hPB.2
  refine ⟨C, fun w hw => ?_⟩
  have heq : Rough.cZ w = ∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    unfold Rough.cZ
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    rw [one_sub_div hp0, inv_div]
  rw [heq]
  exact hC w hw

/-! ## The number of `K0`-sets -/

theorem card_sets_le (N K : ℕ) :
    (((Finset.univ : Finset (Fin N)).powersetCard K).card : ℝ) ≤ ((N : ℝ) + 1) ^ K := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h1 : N.choose K ≤ N ^ K := Nat.choose_le_pow N K
  have h2 : N ^ K ≤ (N + 1) ^ K := Nat.pow_le_pow_left (Nat.le_succ N) K
  have h3 : N.choose K ≤ (N + 1) ^ K := le_trans h1 h2
  exact_mod_cast h3

/-! ## The abstract decomposition -/

/-- The error of one set `S ⊆ I`: `‖∑_{n ∈ S} a(n) (F(n) − Fb(n))‖ ≤ 2 M #{n ∈ I : not good}`. -/
theorem err_le (I S : Finset ℕ) (hSI : S ⊆ I) (a F Fb : ℕ → ℂ) (good : ℕ → Prop) (M : ℝ) (hM : 0 ≤ M)
    (hgood : ∀ n ∈ I, good n → F n = Fb n) (hdiff : ∀ n ∈ I, ‖F n - Fb n‖ ≤ 2)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ M) :
    ‖∑ n ∈ S, a n * (F n - Fb n)‖ ≤ 2 * M * ((I.filter (fun n => ¬ good n)).card : ℝ) := by
  calc ‖∑ n ∈ S, a n * (F n - Fb n)‖ ≤ ∑ n ∈ S, ‖a n * (F n - Fb n)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, (if good n then (0 : ℝ) else 2 * M) := by
        apply Finset.sum_le_sum
        intro n hn
        by_cases hg : good n
        · simp only [hg, ↓reduceIte]
          rw [hgood n (hSI hn) hg, sub_self, mul_zero, norm_zero]
        · simp only [hg, ↓reduceIte]
          rw [norm_mul]
          have h1 := ha n hn
          have h2 := hdiff n (hSI hn)
          have h3 := norm_nonneg (a n)
          have h4 := norm_nonneg (F n - Fb n)
          calc ‖a n‖ * ‖F n - Fb n‖ ≤ M * 2 := mul_le_mul h1 h2 h4 hM
            _ = 2 * M := by ring
    _ = 2 * M * ((S.filter (fun n => ¬ good n)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 2 * M * ((I.filter (fun n => ¬ good n)).card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSI)

/-- The decomposition over a finite family `PS`: `g1 = ∑_T a1 F_T` on `I`, `g2 = ∑_T a2 F_T` on `J ⊆ I`;
`F_T = Fb_T` where good, `‖F_T − Fb_T‖ ≤ 2` everywhere, `‖a1‖, ‖a2‖ ≤ M`; each main difference is at most
`E1`, each bad set at most `E2`. -/
theorem core {ι : Type*} (I J : Finset ℕ) (hJI : J ⊆ I) (PS : Finset ι)
    (a1 a2 g1 g2 : ℕ → ℂ) (F Fb : ι → ℕ → ℂ) (good : ι → ℕ → Prop) (M E1 E2 : ℝ) (hM : 0 ≤ M)
    (hg1 : ∀ n ∈ I, g1 n = ∑ T ∈ PS, a1 n * F T n)
    (hg2 : ∀ n ∈ J, g2 n = ∑ T ∈ PS, a2 n * F T n)
    (hgood : ∀ T ∈ PS, ∀ n ∈ I, good T n → F T n = Fb T n)
    (hdiff : ∀ T ∈ PS, ∀ n ∈ I, ‖F T n - Fb T n‖ ≤ 2)
    (ha1 : ∀ n ∈ I, ‖a1 n‖ ≤ M) (ha2 : ∀ n ∈ J, ‖a2 n‖ ≤ M)
    (h1 : ∀ T ∈ PS, ‖∑ n ∈ I, a1 n * Fb T n - ∑ n ∈ J, a2 n * Fb T n‖ ≤ E1)
    (hbad : ∀ T ∈ PS, ((I.filter (fun n => ¬ good T n)).card : ℝ) ≤ E2) :
    ‖∑ n ∈ I, g1 n - ∑ n ∈ J, g2 n‖ ≤ (PS.card : ℝ) * (E1 + 4 * M * E2) := by
  have hA : ∑ n ∈ I, g1 n = ∑ T ∈ PS, ∑ n ∈ I, a1 n * F T n := by
    rw [Finset.sum_congr rfl hg1]; exact Finset.sum_comm
  have hB : ∑ n ∈ J, g2 n = ∑ T ∈ PS, ∑ n ∈ J, a2 n * F T n := by
    rw [Finset.sum_congr rfl hg2]; exact Finset.sum_comm
  have hsum : ∑ n ∈ I, g1 n - ∑ n ∈ J, g2 n = ∑ T ∈ PS,
      ((∑ n ∈ I, a1 n * Fb T n - ∑ n ∈ J, a2 n * Fb T n) +
        (∑ n ∈ I, a1 n * (F T n - Fb T n) - ∑ n ∈ J, a2 n * (F T n - Fb T n))) := by
    rw [hA, hB, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsum]
  refine le_trans (norm_sum_le _ _) ?_
  have hT : ∀ T ∈ PS, ‖(∑ n ∈ I, a1 n * Fb T n - ∑ n ∈ J, a2 n * Fb T n) +
      (∑ n ∈ I, a1 n * (F T n - Fb T n) - ∑ n ∈ J, a2 n * (F T n - Fb T n))‖ ≤ E1 + 4 * M * E2 := by
    intro T hT
    have e1 := err_le I I (subset_refl I) a1 (F T) (Fb T) (good T) M hM (hgood T hT) (hdiff T hT) ha1
    have e2 := err_le I J hJI a2 (F T) (Fb T) (good T) M hM (hgood T hT) (hdiff T hT) ha2
    have hb := hbad T hT
    have hM2 : 0 ≤ 2 * M := by linarith
    have e3 : 2 * M * ((I.filter (fun n => ¬ good T n)).card : ℝ) ≤ 2 * M * E2 :=
      mul_le_mul_of_nonneg_left hb hM2
    calc _ ≤ ‖∑ n ∈ I, a1 n * Fb T n - ∑ n ∈ J, a2 n * Fb T n‖ +
          ‖∑ n ∈ I, a1 n * (F T n - Fb T n) - ∑ n ∈ J, a2 n * (F T n - Fb T n)‖ := norm_add_le _ _
      _ ≤ E1 + (‖∑ n ∈ I, a1 n * (F T n - Fb T n)‖ + ‖∑ n ∈ J, a2 n * (F T n - Fb T n)‖) :=
          add_le_add (h1 T hT) (norm_sub_le _ _)
      _ ≤ E1 + 4 * M * E2 := by linarith
  calc _ ≤ ∑ T ∈ PS, (E1 + 4 * M * E2) := Finset.sum_le_sum hT
    _ = (PS.card : ℝ) * (E1 + 4 * M * E2) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Growth facts -/

theorem rpow_half_le (L : ℝ) (hL : 16 ≤ L) : L ^ (1 / 2 : ℝ) ≤ L / 4 := by
  have h0 : 0 ≤ L := by linarith
  have hs : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hnn : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg h0 _
  have h4 : 4 ≤ L ^ (1 / 2 : ℝ) := by nlinarith
  have h4' : 4 * L ^ (1 / 2 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right h4 hnn
  linarith

/-- The thresholds in `x`. -/
theorem eventually_facts (κ θ A : ℝ) (hκ : 0 < κ) (hθ : θ ≤ 1 / 2) (hA : 0 ≤ A) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 1 < x ∧ 16 ≤ Real.log x ∧ 1 ≤ x ^ (1 / 2 : ℝ) / 2 ∧
      Real.log x ^ (A + 2) * Real.exp (-(Real.log x ^ κ)) ≤ 1 ∧
      2 * Real.log x ^ (A + 2) * Real.exp (Real.log x ^ θ) ≤ Real.exp (Real.log x / 2) := by
  have hA2 : 0 < A + 2 := by linarith
  have e1 : ∀ᶠ t : ℝ in Filter.atTop, Real.log t ≤ (1 / (A + 2)) * t ^ κ := by
    have h := (isLittleO_log_rpow_atTop hκ).bound (by positivity : (0:ℝ) < 1 / (A + 2))
    filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with t ht ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at ht
    exact ht
  have e2 : ∀ᶠ t : ℝ in Filter.atTop, Real.log t ≤ (1 / (8 * (A + 2))) * t := by
    have h := Real.isLittleO_log_id_atTop.bound (by positivity : (0:ℝ) < 1 / (8 * (A + 2)))
    filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with t ht ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1), id,
      abs_of_nonneg (by linarith)] at ht
    exact ht
  have e3 := (e1.and e2).and (Filter.eventually_ge_atTop (16:ℝ))
  have e4 := Real.tendsto_log_atTop.eventually e3
  have e5 : ∀ᶠ x : ℝ in Filter.atTop, (2:ℝ) ≤ x ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).eventually_ge_atTop _
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp ((e4.and e5).and (Filter.eventually_gt_atTop (1:ℝ)))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨⟨⟨⟨hl1, hl2⟩, hl16⟩, hV⟩, hx1⟩ := hX x hx
  have ht0 : 0 < Real.log x := by linarith
  have ht1 : 1 ≤ Real.log x := by linarith
  have hr : Real.log x ^ (A + 2) = Real.exp (Real.log (Real.log x) * (A + 2)) :=
    Real.rpow_def_of_pos ht0 _
  refine ⟨hx1, hl16, by linarith, ?_, ?_⟩
  · rw [hr, ← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have h' := mul_le_mul_of_nonneg_right hl1 hA2.le
    have e : 1 / (A + 2) * Real.log x ^ κ * (A + 2) = Real.log x ^ κ := by field_simp
    rw [e] at h'
    linarith
  · have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hθt : Real.log x ^ θ ≤ Real.log x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hθ
    have hh := rpow_half_le (Real.log x) hl16
    have h' := mul_le_mul_of_nonneg_right hl2 hA2.le
    have e : 1 / (8 * (A + 2)) * Real.log x * (A + 2) = Real.log x / 8 := by field_simp
    rw [e] at h'
    rw [hr]
    calc 2 * Real.exp (Real.log (Real.log x) * (A + 2)) * Real.exp (Real.log x ^ θ)
        = Real.exp (Real.log 2 + Real.log (Real.log x) * (A + 2) + Real.log x ^ θ) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (Real.log x / 2) := Real.exp_le_exp.mpr (by linarith)

/-- The final bookkeeping, as an inequality between reals. -/
theorem bookkeeping (card L y k cp cz e1 e2 P Pm : ℝ)
    (hcard : card ≤ L) (hL : 0 < L) (hy : 1 ≤ y) (hk : 0 ≤ k) (hcp : 0 ≤ cp) (hcz0 : 0 ≤ cz)
    (hcz : cz ≤ cp * L) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (hPm : 0 ≤ Pm) (hLL : L * Pm = P)
    (hA : L ^ 2 * e1 ≤ P) (hB : L ^ 2 * e2 ≤ y * P) :
    card * (k * y * Pm + 4 * cz * (2 * (y + 1) * e1 + e2)) ≤ (k + 20 * cp) * y * P := by
  have hy0 : 0 ≤ y := by linarith
  have hinner : 0 ≤ k * y * Pm + 4 * cz * (2 * (y + 1) * e1 + e2) := by positivity
  have h1 : card * (k * y * Pm + 4 * cz * (2 * (y + 1) * e1 + e2)) ≤
      L * (k * y * Pm + 4 * cz * (2 * (y + 1) * e1 + e2)) := mul_le_mul_of_nonneg_right hcard hinner
  have h2 : L * cz ≤ cp * L ^ 2 := by
    calc L * cz ≤ L * (cp * L) := mul_le_mul_of_nonneg_left hcz hL.le
      _ = cp * L ^ 2 := by ring
  have h3 : L * (4 * cz * (2 * (y + 1) * e1 + e2)) ≤ 4 * cp * ((2 * (y + 1) * e1 + e2) * L ^ 2) := by
    calc L * (4 * cz * (2 * (y + 1) * e1 + e2)) = 4 * (2 * (y + 1) * e1 + e2) * (L * cz) := by ring
      _ ≤ 4 * (2 * (y + 1) * e1 + e2) * (cp * L ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * cp * ((2 * (y + 1) * e1 + e2) * L ^ 2) := by ring
  have h4 : (2 * (y + 1) * e1 + e2) * L ^ 2 ≤ 4 * y * P + y * P := by
    have hL2e1 : 0 ≤ L ^ 2 * e1 := by positivity
    have a1 : 2 * (y + 1) * (L ^ 2 * e1) ≤ 4 * y * (L ^ 2 * e1) :=
      mul_le_mul_of_nonneg_right (by linarith) hL2e1
    have a2 : 4 * y * (L ^ 2 * e1) ≤ 4 * y * P := mul_le_mul_of_nonneg_left hA (by linarith)
    have e : (2 * (y + 1) * e1 + e2) * L ^ 2 = 2 * (y + 1) * (L ^ 2 * e1) + L ^ 2 * e2 := by ring
    rw [e]
    linarith
  have h5 : L * (k * y * Pm) = k * y * P := by rw [← hLL]; ring
  have h6 : 4 * cp * ((2 * (y + 1) * e1 + e2) * L ^ 2) ≤ 4 * cp * (4 * y * P + y * P) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  calc card * (k * y * Pm + 4 * cz * (2 * (y + 1) * e1 + e2))
      ≤ L * (k * y * Pm + 4 * cz * (2 * (y + 1) * e1 + e2)) := h1
    _ = L * (k * y * Pm) + L * (4 * cz * (2 * (y + 1) * e1 + e2)) := by ring
    _ ≤ k * y * P + 4 * cp * (4 * y * P + y * P) := by rw [h5]; linarith
    _ = (k + 20 * cp) * y * P := by ring

/-! ## The root (C6) -/

theorem mainMarkedModel_of (hMM : OmPlan.OmMarkedModel) (hAB : MobPlan.AmpBridge)
    (hBP : MobPlan.BandProduct) (hVB : SqModel.VwBounds) (hOT : OmModel.MainOmTwist)
    (hZM : OmModel.ZOmMultD) (hSP : OmModel.ShiftPin) : OmModel.MainMarkedModel := by
  intro hTI hAp hVIn hT12 hMTI hPB hV3 hPsi A c κ θ K0 hA hc hκ hκθ hcon hK0
  have hOTB : OmModel.OmTwistBody := hOT hPsi
  have hθh : θ ≤ 1 / 2 := by linarith
  have hc1 : (1:ℝ) ≤ c := by linarith
  -- (C5) at `Asv = A + 1`; BandProduct at `K = K0`, `ε = 1`; AmpBridge (iv) at `a = 1`, `b = 2`
  obtain ⟨K1, x1, h1⟩ := hMM hTI hAp hVIn hT12 hMTI hPB hOTB c κ θ (A + 1) K0 hc hκ hκθ hcon
    (by linarith) hK0
  obtain ⟨Cb, xb, hbp⟩ := hBP hV3 c κ θ hc hκ hκθ K0 1 one_pos
  obtain ⟨xc, hxc⟩ := hAB.2.2.2.1 1 2 κ θ c le_rfl hκ hc1
  obtain ⟨CP, hCP⟩ := cZ_le_log hPB
  obtain ⟨X0, hX0⟩ := eventually_facts κ θ A hκ hθh hA.le
  -- `B1 = 1`, `K = |K1| + 20 |C|`; all chosen before `z` and `w`
  refine ⟨1, |K1| + 20 * |CP|, max (max x1 xb) (max xc X0), ?_⟩
  intro x hx y hy1 hy2 z w hz hw1 hw2
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc' : xc ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hX0' : X0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hx1', hL16, hVx, hF1, hF2⟩ := hX0 x hX0'
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hy1' : 1 ≤ y := le_trans hVx hy1
  have hy0 : 0 ≤ y := by linarith
  -- `B1 = 1`: rewrite `L ^ (1 : ℝ)` in place (a real power left in the context misleads `linarith`)
  rw [Real.rpow_one] at hw1
  have hw1' : Real.log x ≤ w := hw1
  -- `c(w) ≤ |C| L`
  have hw3 : 3 ≤ w := by linarith
  have hwpos : 0 < w := by linarith
  have hlogw : Real.log w ≤ Real.log x := by
    have h1' : Real.log w ≤ Real.log x ^ (1 / 2 : ℝ) := by
      have := Real.log_le_log hwpos hw2
      rwa [Real.log_exp] at this
    have h2' := rpow_half_le (Real.log x) hL16
    linarith
  have hlogw0 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have hcz0 := cZ_nonneg hVB w
  have hcz : Rough.cZ w ≤ |CP| * Real.log x := by
    calc Rough.cZ w ≤ CP * Real.log w := hCP w hw3
      _ ≤ |CP| * Real.log w := mul_le_mul_of_nonneg_right (le_abs_self _) hlogw0
      _ ≤ |CP| * Real.log x := mul_le_mul_of_nonneg_left hlogw (abs_nonneg _)
  -- the indexing (ShiftPin) and `z^Ω` (ZOmMultD)
  have hsh : ∀ n : ℕ, ((n : ℤ) + 2).toNat = n + 2 := fun n => (hSP.1 n).2
  have hodd : ∀ n : ℕ, Odd n ↔ Nat.Coprime n (Cof2Plan.M0 1 2) := hSP.2.2.1
  have hMD : Mob.MultD (OmModel.zOm z) := (hZM z hz).1
  have hzn : ∀ n : ℕ, ‖OmModel.zOm z n‖ ≤ 1 := hMD.2.2
  -- the `K0`-sets and their `Dirty.Data` (AmpBridge (v)); `#PS ≤ (N_* + 1)^K0 ≤ L` (BandProduct)
  have hv := hAB.2.2.2.2 x κ θ c hx1' hκ hc1
  choose Xof hXof using fun T => (hv.2.2.2 T).1
  have hcardPS : (((Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0).card : ℝ) ≤
      Real.log x := by
    have h2' := (hbp x hxb).2.2.1
    rw [Real.rpow_one] at h2'
    exact le_trans (card_sets_le _ _) h2'
  -- AmpBridge (i) at `K = K0`
  have hsplit : ∀ n : ℕ,
      (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then (1:ℂ) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0,
        ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ) := by
    intro n
    have h := hAB.1 x κ θ c hx1'.le hc1 K0 hK0 (n + 2)
    rw [← Rat.cast_sum, ← h]
    split_ifs <;> simp
  have hg1 : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
        ((Cof2.Lw w n : ℝ) : ℂ) * OmModel.zOm z (n + 2) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0,
        ((Cof2.Lw w n : ℝ) : ℂ) * (OmModel.zOm z (n + 2) *
          ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ)) := by
    intro n _
    have e : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0,
        ((Cof2.Lw w n : ℝ) : ℂ) * (OmModel.zOm z (n + 2) *
          ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ)) =
        (((Cof2.Lw w n : ℝ) : ℂ) * OmModel.zOm z (n + 2)) *
          ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ) := fun T _ => by ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← hsplit n]
    split_ifs <;> ring
  have hg2 : ∀ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
      (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
        OmModel.zOm z (n + 2) * ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0,
        ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) * (OmModel.zOm z (n + 2) *
          ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ)) := by
    intro n _
    have e : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0,
        ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) * (OmModel.zOm z (n + 2) *
          ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ)) =
        (((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) * OmModel.zOm z (n + 2)) *
          ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ) := fun T _ => by ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← hsplit n]
    split_ifs <;> ring
  -- AmpBridge (ii): the identity where no prime of a band of `T` divides `N` twice
  have hgood : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0,
      ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (n + 2) →
      OmModel.zOm z (n + 2) * ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ) =
        TypeI.Fb (Xof T) (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
          (n + 2) := by
    intro T hT n _ hns
    have hT1 : 1 ≤ T.card := by rw [(Finset.mem_powersetCard.mp hT).2]; exact hK0
    exact hAB.2.1 x κ θ c hx1'.le hc1 T (Xof T) hT1 (hXof T) (OmModel.zOm z) hMD _ hns
  -- AmpBridge (iii): `|z^Ω F_T − 𝔉_T| ≤ 2`
  have hdiff : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0,
      ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      ‖OmModel.zOm z (n + 2) * ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ) -
        TypeI.Fb (Xof T) (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
          (n + 2)‖ ≤ 2 := by
    intro T hT n _
    have hT1 : 1 ≤ T.card := by rw [(Finset.mem_powersetCard.mp hT).2]; exact hK0
    have h3 := hAB.2.2.1 x κ θ c hx1'.le hc1 T (Xof T) hT1 (hXof T) (OmModel.zOm z) hzn
    have hFb := h3.1 (n + 2)
    have hF : ‖((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ)‖ ≤ 1 := by
      rcases h3.2.1 (n + 2) with h | h <;> rw [h] <;> simp
    have hb := hzn (n + 2)
    have hprod : ‖OmModel.zOm z (n + 2) *
        ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ)‖ ≤ 1 := by
      rw [norm_mul]
      calc _ ≤ 1 * 1 := mul_le_mul hb hF (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have := norm_sub_le (OmModel.zOm z (n + 2) *
          ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ))
        (TypeI.Fb (Xof T) (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
          (n + 2))
    linarith
  -- the weights
  have ha1 : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ‖((Cof2.Lw w n : ℝ) : ℂ)‖ ≤ Rough.cZ w := by
    intro n _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Lw_nonneg hcz0 n)]
    exact Lw_le hcz0 n
  have ha2 : ∀ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
      ‖((SqModel.vw 2 w (n + 2) : ℝ) : ℂ)‖ ≤ Rough.cZ w := by
    intro n _
    obtain ⟨hv0, hv1⟩ := hVB 2 w (n + 2)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv0]
    exact hv1
  -- (C5) at `Asv = A + 1`, one `K0`-set at a time
  have hMM' : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0,
      ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) *
          TypeI.Fb (Xof T) (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
            (n + 2) -
        ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
          ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) *
          TypeI.Fb (Xof T) (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
            (n + 2)‖ ≤
      |K1| * y * Real.log x ^ (-(A + 1)) := by
    intro T hT
    have hTc : T.card = K0 := (Finset.mem_powersetCard.mp hT).2
    have h := h1 x hx1 y hy1 hy2 T (Xof T) hTc (hXof T) w hw1' hw2 z hz
    unfold Cof2Plan.Sn at h
    simp only [Nat.cast_one, one_mul, hsh] at h
    have hJ : (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)) =
        (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n) :=
      Finset.filter_congr (fun n _ => (hodd n).symm)
    rw [hJ] at h
    have e : ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
          ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) *
          TypeI.Fb (Xof T) (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
            (n + 2) =
        ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
          TypeI.Fb (Xof T) (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
            (n + 2) * ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) :=
      Finset.sum_congr rfl (fun n _ => mul_comm _ _)
    rw [e]
    refine le_trans h ?_
    have hp : 0 ≤ y * Real.log x ^ (-(A + 1)) := mul_nonneg hy0 (Real.rpow_nonneg hLpos.le _)
    calc K1 * y * Real.log x ^ (-(A + 1)) = K1 * (y * Real.log x ^ (-(A + 1))) := by ring
      _ ≤ |K1| * (y * Real.log x ^ (-(A + 1))) := mul_le_mul_of_nonneg_right (le_abs_self _) hp
      _ = |K1| * y * Real.log x ^ (-(A + 1)) := by ring
  -- AmpBridge (iv) at `a = 1`, `b = 2`: the exceptional `n`
  have hbad : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0,
      (((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
        ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (n + 2))).card : ℝ) ≤
      2 * (y + 1) * Real.exp (-(Real.log x ^ κ)) + Real.exp (Real.log x ^ θ) := by
    intro T _
    have h := hxc x hxc' T ⌊y⌋₊ ⌊2 * y⌋₊ (by positivity)
    simp only [Nat.cast_one, one_mul, hsh] at h
    refine le_trans h ?_
    have hfl : ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := Nat.floor_mono (by linarith)
    have hsub : ((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) ≤ y + 1 := by
      rw [Nat.cast_sub hfl]
      have a1 : (⌊2 * y⌋₊ : ℝ) ≤ 2 * y := Nat.floor_le (by linarith)
      have a2 : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
      linarith
    have he : 0 ≤ Real.exp (-(Real.log x ^ κ)) := (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_right hsub he
    linarith
  have hmain := core (Ioc ⌊y⌋₊ ⌊2 * y⌋₊)
    ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n))
    (Finset.filter_subset _ _) ((Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0)
    (fun n => ((Cof2.Lw w n : ℝ) : ℂ)) (fun n => ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ))
    (fun n => if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
        ((Cof2.Lw w n : ℝ) : ℂ) * OmModel.zOm z (n + 2) else 0)
    (fun n => if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
        OmModel.zOm z (n + 2) * ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) else 0)
    (fun T n => OmModel.zOm z (n + 2) * ((Amp.F (MobPlan.bands x κ θ c) T (n + 2) : ℚ) : ℂ))
    (fun T n => TypeI.Fb (Xof T) (EngineEnd.sig (OmModel.zOm z))
        (MobPlan.gamT x κ θ c T (OmModel.zOm z)) (n + 2))
    (fun T n => Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (n + 2))
    (Rough.cZ w) (|K1| * y * Real.log x ^ (-(A + 1)))
    (2 * (y + 1) * Real.exp (-(Real.log x ^ κ)) + Real.exp (Real.log x ^ θ))
    hcz0 hg1 hg2 hgood hdiff ha1 ha2 hMM' hbad
  refine le_trans hmain ?_
  -- the bookkeeping: `L · L^{−A−1} = L^{−A}`, `L² e^{−L^κ} ≤ L^{−A}`, `L² e^{L^θ} ≤ y L^{−A}`
  have hQ0 : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLpos _
  have hQ2 : Real.log x ^ (A + 2) = Real.log x ^ A * Real.log x ^ 2 := by
    rw [Real.rpow_add hLpos, Real.rpow_two]
  have hPQ : Real.log x ^ (-A) = (Real.log x ^ A)⁻¹ := Real.rpow_neg hLpos.le _
  have hLL : Real.log x * Real.log x ^ (-(A + 1)) = Real.log x ^ (-A) := by
    rw [show -A = 1 + (-(A + 1)) by ring, Real.rpow_add hLpos, Real.rpow_one]
  have hA' : Real.log x ^ 2 * Real.exp (-(Real.log x ^ κ)) ≤ Real.log x ^ (-A) := by
    rw [hQ2] at hF1
    rw [hPQ]
    calc Real.log x ^ 2 * Real.exp (-(Real.log x ^ κ))
        = (Real.log x ^ A)⁻¹ *
            (Real.log x ^ A * Real.log x ^ 2 * Real.exp (-(Real.log x ^ κ))) := by
          rw [mul_assoc (Real.log x ^ A), ← mul_assoc, inv_mul_cancel₀ hQ0.ne', one_mul]
      _ ≤ (Real.log x ^ A)⁻¹ * 1 := mul_le_mul_of_nonneg_left hF1 (inv_nonneg.mpr hQ0.le)
      _ = (Real.log x ^ A)⁻¹ := mul_one _
  have hB' : Real.log x ^ 2 * Real.exp (Real.log x ^ θ) ≤ y * Real.log x ^ (-A) := by
    have hx2 : Real.exp (Real.log x / 2) = x ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
    rw [hQ2, hx2] at hF2
    have hQy : Real.log x ^ A * Real.log x ^ 2 * Real.exp (Real.log x ^ θ) ≤ y := by linarith
    rw [hPQ]
    calc Real.log x ^ 2 * Real.exp (Real.log x ^ θ)
        = (Real.log x ^ A)⁻¹ *
            (Real.log x ^ A * Real.log x ^ 2 * Real.exp (Real.log x ^ θ)) := by
          rw [mul_assoc (Real.log x ^ A), ← mul_assoc, inv_mul_cancel₀ hQ0.ne', one_mul]
      _ ≤ (Real.log x ^ A)⁻¹ * y := mul_le_mul_of_nonneg_left hQy (inv_nonneg.mpr hQ0.le)
      _ = y * (Real.log x ^ A)⁻¹ := mul_comm _ _
  exact bookkeeping _ (Real.log x) y |K1| |CP| (Rough.cZ w) (Real.exp (-(Real.log x ^ κ)))
    (Real.exp (Real.log x ^ θ)) (Real.log x ^ (-A)) (Real.log x ^ (-(A + 1)))
    hcardPS hLpos hy1' (abs_nonneg _) (abs_nonneg _) hcz0 hcz (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.rpow_nonneg hLpos.le _) hLL hA' hB'

end OmRoot1613
