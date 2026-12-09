import SqModelPlan
import MobPlan
import OwnerSqPins

/-!
# unit : route step (5), `SqPlan.MarkedRange` (node n96)

`SqMarkedRange1437.markedRange_of` derives the frozen `SqPlan.MarkedRange` (SqModelPlan.lean, sha256 3e6499da...)
from four frozen statements, in this order of hypotheses (`pg lean n96 --uses n87 --uses n67 --uses n68 --uses n48`):
`SqPlan.MarkedModel` (n87), `MobPlan.AmpBridge` (n67), `MobPlan.BandProduct` (n68), `SqModel.VwBounds` (n48).
One pack file is imported: `OwnerSqPins` (sqtwist_owner: `b(1) = 1`, `b` multiplicative, `0 ≤ b ≤ 1`).

Route (`N = n + ν`, `L = log x`, `I = (⌊y⌋, ⌊2y⌋]`, `J = {n ∈ I : (n, 2|ν|) = 1}`, `PS` = the sets of one band):
* `AmpBridge` (i) at `K = 1`: `1_{ϖ(N) ≥ 1} = ∑_{T ∈ PS} F_T(N)`; (v): each `T` is carried by some `X`.
* `AmpBridge` (ii) for `f = b` (`Mob.MultD b` from `OwnerSqPins`): `b(N) F_T(N) = 𝔉_T(N)` unless a prime of the
 band of `T` divides `N` twice; (iii): `|𝔉_T| ≤ 1` and `F_T ∈ {0, 1}`, so `|b F_T − 𝔉_T| ≤ 2` always.
* the weights: `0 ≤ Λ_w ≤ c(w)`, `0 ≤ v_w ≤ c(w)` (`VwBounds`), `c(w) ≤ C log w ≤ |C| L` (`PrimeBounds`, `w ≥ 3`).
* `AmpBridge` (iv) at `a = 1`, `b = ν`: the exceptional `n ∈ I` number at most `2(y + 1) e^{−L^κ} + e^{L^θ}`.
* `MarkedModel` at `Asv + 1` for each `T ∈ PS`: `≤ K1 y L^{−Asv−1}`.
* `BandProduct` at `K = 1`, `ε = 1`: `#PS = N_* ≤ N_* + 1 ≤ L`.
Constant `K = |K1| + 20 |C|`; `x0` makes `x > 1`, `L ≥ 16`, `|ν| + 1 ≤ x^{1/2}/2`, `L^{Asv+2} e^{−L^κ} ≤ 1` and
`2 L^{Asv+2} e^{L^θ} ≤ e^{L/2}` (`θ < 1/2`).
-/

open Finset
open Classical

namespace SqMarkedRange1437

/-! ## `b`, `Λ_w`, `c(w)` -/

/-- `b` with complex values is multiplicative with values in the unit disc. -/
theorem multD_bC : Mob.MultD SqModel.bC := by
  have hMP : Sq.MultPin := OwnerSqPins.multPin
  unfold Sq.MultPin at hMP
  obtain ⟨h1, hm, h0⟩ := hMP
  refine ⟨?_, ?_, ?_⟩
  · unfold SqModel.bC; rw [h1]; simp
  · intro m n hmn
    unfold SqModel.bC; rw [hm m n hmn]; push_cast; ring
  · intro n
    unfold SqModel.bC
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 n)]
    exact OwnerSqPins.lePin n

theorem norm_bC_le (n : ℕ) : ‖SqModel.bC n‖ ≤ 1 := multD_bC.2.2 n

theorem cZ_nonneg (hVB : SqModel.VwBounds) (w : ℝ) : 0 ≤ Rough.cZ w :=
  le_trans (hVB 1 w 0).1 (hVB 1 w 0).2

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
        · rw [if_pos hg, hgood n (hSI hn) hg, sub_self, mul_zero, norm_zero]
        · rw [if_neg hg, norm_mul]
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

/-- The decomposition: `g1 = ∑_T a1 F_T` on `I`, `g2 = ∑_T a2 F_T` on `J ⊆ I`; `F_T = Fb_T` where good,
`‖F_T − Fb_T‖ ≤ 2` everywhere, `‖a1‖, ‖a2‖ ≤ M`; each main difference is at most `E1`, each bad set at most `E2`. -/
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
theorem eventually_facts (κ θ A V : ℝ) (hκ : 0 < κ) (hθ : θ ≤ 1 / 2) (hA : 0 ≤ A) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 1 < x ∧ 16 ≤ Real.log x ∧ V ≤ x ^ (1 / 2 : ℝ) / 2 ∧
      Real.log x ^ (A + 2) * Real.exp (-(Real.log x ^ κ)) ≤ 1 ∧
      2 * Real.log x ^ (A + 2) * Real.exp (Real.log x ^ θ) ≤ Real.exp (Real.log x / 2) := by
  have hA2 : 0 < A + 2 := by linarith
  have hA2' : A + 2 ≠ 0 := hA2.ne'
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
  have e5 : ∀ᶠ x : ℝ in Filter.atTop, 2 * V ≤ x ^ (1 / 2 : ℝ) :=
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
  have hS : 0 ≤ 2 * (y + 1) * e1 + e2 := by positivity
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

/-! ## Route step (5) -/

theorem markedRange_of (hMM : SqPlan.MarkedModel) (hAB : MobPlan.AmpBridge)
    (hBP : MobPlan.BandProduct) (hVB : SqModel.VwBounds) : SqPlan.MarkedRange := by
  intro hTI hAp hVIn hT12 hMTI hPB hV3 hBT c κ θ Asv ν hc hκ hκθ hcon hAsv hν
  have hθh : θ ≤ 1 / 2 := by linarith
  have hc1 : (1:ℝ) ≤ c := by linarith
  obtain ⟨K1, x1, h1⟩ := hMM hTI hAp hVIn hT12 hMTI hPB hBT c κ θ (Asv + 1) ν hc hκ hκθ hcon
    (by linarith) hν
  obtain ⟨Cb, xb, hbp⟩ := hBP hV3 c κ θ hc hκ hκθ 1 1 one_pos
  obtain ⟨xc, hxc⟩ := hAB.2.2.2.1 1 ν κ θ c le_rfl hκ hc1
  obtain ⟨CP, hCP⟩ := cZ_le_log hPB
  obtain ⟨X0, hX0⟩ := eventually_facts κ θ Asv (|(ν:ℝ)| + 1) hκ hθh hAsv.le
  refine ⟨|K1| + 20 * |CP|, max (max x1 xb) (max xc X0), ?_⟩
  intro x hx y hy1 hy2 w hw1 hw2
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc' : xc ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hX0' : X0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hx1', hL16, hνx, hF1, hF2⟩ := hX0 x hX0'
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hνy : |(ν:ℝ)| + 1 ≤ y := le_trans hνx hy1
  have hy1' : 1 ≤ y := by have := abs_nonneg (ν:ℝ); linarith
  have hy0 : 0 ≤ y := by linarith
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
  -- `N = n + ν ≥ 1` on the range, and `⌊y⌋ + ν ≥ 0`
  have hpos_n : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, 0 < (n : ℤ) + ν := by
    intro n hn
    have hn1 : ⌊y⌋₊ < n := (Finset.mem_Ioc.mp hn).1
    have hyn : y < (n : ℝ) := (Nat.floor_lt hy0).mp hn1
    have hνabs : -(ν:ℝ) ≤ |(ν:ℝ)| := neg_le_abs _
    have : (0:ℝ) < (n:ℝ) + (ν:ℝ) := by linarith
    exact_mod_cast this
  have h0 : 0 ≤ ((1:ℕ) : ℤ) * ((⌊y⌋₊ : ℕ) : ℤ) + ν := by
    have hfl : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
    have hνabs : -(ν:ℝ) ≤ |(ν:ℝ)| := neg_le_abs _
    have h' : (0:ℝ) < (⌊y⌋₊ : ℝ) + (ν:ℝ) := by linarith
    have h'' : (0:ℤ) < ((⌊y⌋₊ : ℕ) : ℤ) + ν := by exact_mod_cast h'
    simp only [Nat.cast_one, one_mul]
    exact h''.le
  -- the one-band sets and their `Dirty.Data` (AmpBridge (v)); `#PS = N_* ≤ L` (BandProduct)
  have hv := hAB.2.2.2.2 x κ θ c hx1' hκ hc1
  choose Xof hXof using fun T => (hv.2.2.2 T).1
  have hcardPS : (((Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1).card : ℝ) ≤
      Real.log x := by
    have h1' : ((Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1).card =
        MobPlan.Nstar x κ θ c := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right]
    have h2' := (hbp x hxb).2.2.1
    rw [pow_one, Real.rpow_one] at h2'
    rw [h1']
    linarith
  -- AmpBridge (i) at `K = 1`
  have hsplit : ∀ n : ℕ,
      (if 1 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat) then (1:ℂ) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1,
        ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ) := by
    intro n
    have h := hAB.1 x κ θ c hx1'.le hc1 1 le_rfl (((n : ℤ) + ν).toNat)
    rw [← Rat.cast_sum, ← h]
    split_ifs <;> simp
  have hg1 : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      (if 1 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat) then
        ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1,
        ((Cof2.Lw w n : ℝ) : ℂ) * (SqModel.bC (((n : ℤ) + ν).toNat) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ)) := by
    intro n hn
    have hat : Mob.atInt SqModel.bC ((n : ℤ) + ν) = SqModel.bC (((n : ℤ) + ν).toNat) := by
      unfold Mob.atInt; rw [if_pos (hpos_n n hn)]
    rw [hat]
    have e : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1,
        ((Cof2.Lw w n : ℝ) : ℂ) * (SqModel.bC (((n : ℤ) + ν).toNat) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ)) =
        (((Cof2.Lw w n : ℝ) : ℂ) * SqModel.bC (((n : ℤ) + ν).toNat)) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ) := fun T _ => by ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← hsplit n]
    split_ifs <;> simp
  have hg2 : ∀ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
      (if 1 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat) then
        Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1,
        ((SqModel.vw ν w (((n : ℤ) + ν).toNat) : ℝ) : ℂ) * (SqModel.bC (((n : ℤ) + ν).toNat) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ)) := by
    intro n hnJ
    have hn : n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊ := (Finset.mem_filter.mp hnJ).1
    have hat : Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν) =
        ((SqModel.vw ν w (((n : ℤ) + ν).toNat) : ℝ) : ℂ) * SqModel.bC (((n : ℤ) + ν).toNat) := by
      unfold Mob.atInt; rw [if_pos (hpos_n n hn)]
      unfold SqModel.bv SqModel.bC; push_cast; ring
    rw [hat]
    have e : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1,
        ((SqModel.vw ν w (((n : ℤ) + ν).toNat) : ℝ) : ℂ) * (SqModel.bC (((n : ℤ) + ν).toNat) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ)) =
        (((SqModel.vw ν w (((n : ℤ) + ν).toNat) : ℝ) : ℂ) * SqModel.bC (((n : ℤ) + ν).toNat)) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ) := fun T _ => by ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← hsplit n]
    split_ifs <;> simp
  -- AmpBridge (ii): the identity where no prime of the band of `T` divides `N` twice
  have hgood : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1,
      ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) →
      SqModel.bC (((n : ℤ) + ν).toNat) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ) =
        TypeI.Fb (Xof T) (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
          (((n : ℤ) + ν).toNat) := by
    intro T hT n _ hns
    have hT1 : 1 ≤ T.card := by rw [(Finset.mem_powersetCard.mp hT).2]
    exact hAB.2.1 x κ θ c hx1'.le hc1 T (Xof T) hT1 (hXof T) SqModel.bC multD_bC _ hns
  -- AmpBridge (iii): `|b F_T − 𝔉_T| ≤ 2`
  have hdiff : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1,
      ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      ‖SqModel.bC (((n : ℤ) + ν).toNat) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ) -
        TypeI.Fb (Xof T) (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
          (((n : ℤ) + ν).toNat)‖ ≤ 2 := by
    intro T hT n _
    have hT1 : 1 ≤ T.card := by rw [(Finset.mem_powersetCard.mp hT).2]
    have h3 := hAB.2.2.1 x κ θ c hx1'.le hc1 T (Xof T) hT1 (hXof T) SqModel.bC norm_bC_le
    have hFb := h3.1 (((n : ℤ) + ν).toNat)
    have hF : ‖((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ)‖ ≤ 1 := by
      rcases h3.2.1 (((n : ℤ) + ν).toNat) with h | h <;> rw [h] <;> simp
    have hb := norm_bC_le (((n : ℤ) + ν).toNat)
    have hprod : ‖SqModel.bC (((n : ℤ) + ν).toNat) *
        ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ)‖ ≤ 1 := by
      rw [norm_mul]
      calc _ ≤ 1 * 1 := mul_le_mul hb hF (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have := norm_sub_le (SqModel.bC (((n : ℤ) + ν).toNat) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ))
        (TypeI.Fb (Xof T) (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
          (((n : ℤ) + ν).toNat))
    linarith
  -- the weights
  have ha1 : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ‖((Cof2.Lw w n : ℝ) : ℂ)‖ ≤ Rough.cZ w := by
    intro n _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Lw_nonneg hcz0 n)]
    exact Lw_le hcz0 n
  have ha2 : ∀ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
      ‖((SqModel.vw ν w (((n : ℤ) + ν).toNat) : ℝ) : ℂ)‖ ≤ Rough.cZ w := by
    intro n _
    obtain ⟨hv0, hv1⟩ := hVB ν w (((n : ℤ) + ν).toNat)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv0]
    exact hv1
  -- MarkedModel at `Asv + 1`, one band at a time
  have hMM' : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1,
      ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) *
          TypeI.Fb (Xof T) (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
            (((n : ℤ) + ν).toNat) -
        ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
          ((SqModel.vw ν w (((n : ℤ) + ν).toNat) : ℝ) : ℂ) *
          TypeI.Fb (Xof T) (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
            (((n : ℤ) + ν).toNat)‖ ≤
      |K1| * y * Real.log x ^ (-(Asv + 1)) := by
    intro T hT
    have hTc : T.card = 1 := (Finset.mem_powersetCard.mp hT).2
    have h := h1 x hx1 y hy1 hy2 T (Xof T) hTc (hXof T) w hw1 hw2
    unfold Cof2Plan.Sn at h
    simp only [Nat.cast_one, one_mul] at h
    have e : ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
          ((SqModel.vw ν w (((n : ℤ) + ν).toNat) : ℝ) : ℂ) *
          TypeI.Fb (Xof T) (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
            (((n : ℤ) + ν).toNat) =
        ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
          TypeI.Fb (Xof T) (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
            (((n : ℤ) + ν).toNat) * ((SqModel.vw ν w (((n : ℤ) + ν).toNat) : ℝ) : ℂ) :=
      Finset.sum_congr rfl (fun n _ => mul_comm _ _)
    rw [e]
    refine le_trans h ?_
    have hp : 0 ≤ y * Real.log x ^ (-(Asv + 1)) := mul_nonneg hy0 (Real.rpow_nonneg hLpos.le _)
    calc K1 * y * Real.log x ^ (-(Asv + 1)) = K1 * (y * Real.log x ^ (-(Asv + 1))) := by ring
      _ ≤ |K1| * (y * Real.log x ^ (-(Asv + 1))) := mul_le_mul_of_nonneg_right (le_abs_self _) hp
      _ = |K1| * y * Real.log x ^ (-(Asv + 1)) := by ring
  -- AmpBridge (iv) at `a = 1`, `b = ν`: the exceptional `n`
  have hbad : ∀ T ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1,
      (((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
        ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat))).card : ℝ) ≤
      2 * (y + 1) * Real.exp (-(Real.log x ^ κ)) + Real.exp (Real.log x ^ θ) := by
    intro T _
    have h := hxc x hxc' T ⌊y⌋₊ ⌊2 * y⌋₊ h0
    simp only [Nat.cast_one, one_mul] at h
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
    ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)))
    (Finset.filter_subset _ _) ((Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard 1)
    (fun n => ((Cof2.Lw w n : ℝ) : ℂ)) (fun n => ((SqModel.vw ν w (((n : ℤ) + ν).toNat) : ℝ) : ℂ))
    (fun n => if 1 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat) then
        ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν) else 0)
    (fun n => if 1 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat) then
        Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν) else 0)
    (fun T n => SqModel.bC (((n : ℤ) + ν).toNat) *
        ((Amp.F (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat) : ℚ) : ℂ))
    (fun T n => TypeI.Fb (Xof T) (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
        (((n : ℤ) + ν).toNat))
    (fun T n => Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((n : ℤ) + ν).toNat))
    (Rough.cZ w) (|K1| * y * Real.log x ^ (-(Asv + 1)))
    (2 * (y + 1) * Real.exp (-(Real.log x ^ κ)) + Real.exp (Real.log x ^ θ))
    hcz0 hg1 hg2 hgood hdiff ha1 ha2 hMM' hbad
  refine le_trans hmain ?_
  -- the bookkeeping: `L · L^{−Asv−1} = L^{−Asv}`, `L² e^{−L^κ} ≤ L^{−Asv}`, `L² e^{L^θ} ≤ y L^{−Asv}`
  have hQ0 : 0 < Real.log x ^ Asv := Real.rpow_pos_of_pos hLpos _
  have hQ2 : Real.log x ^ (Asv + 2) = Real.log x ^ Asv * Real.log x ^ 2 := by
    rw [Real.rpow_add hLpos, Real.rpow_two]
  have hPQ : Real.log x ^ (-Asv) = (Real.log x ^ Asv)⁻¹ := Real.rpow_neg hLpos.le _
  have hLL : Real.log x * Real.log x ^ (-(Asv + 1)) = Real.log x ^ (-Asv) := by
    rw [show -Asv = 1 + (-(Asv + 1)) by ring, Real.rpow_add hLpos, Real.rpow_one]
  have hA : Real.log x ^ 2 * Real.exp (-(Real.log x ^ κ)) ≤ Real.log x ^ (-Asv) := by
    rw [hQ2] at hF1
    rw [hPQ]
    calc Real.log x ^ 2 * Real.exp (-(Real.log x ^ κ))
        = (Real.log x ^ Asv)⁻¹ *
            (Real.log x ^ Asv * Real.log x ^ 2 * Real.exp (-(Real.log x ^ κ))) := by
          rw [mul_assoc (Real.log x ^ Asv), ← mul_assoc, inv_mul_cancel₀ hQ0.ne', one_mul]
      _ ≤ (Real.log x ^ Asv)⁻¹ * 1 := mul_le_mul_of_nonneg_left hF1 (inv_nonneg.mpr hQ0.le)
      _ = (Real.log x ^ Asv)⁻¹ := mul_one _
  have hB : Real.log x ^ 2 * Real.exp (Real.log x ^ θ) ≤ y * Real.log x ^ (-Asv) := by
    have hx2 : Real.exp (Real.log x / 2) = x ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
    rw [hQ2, hx2] at hF2
    have hQy : Real.log x ^ Asv * Real.log x ^ 2 * Real.exp (Real.log x ^ θ) ≤ y := by linarith
    rw [hPQ]
    calc Real.log x ^ 2 * Real.exp (Real.log x ^ θ)
        = (Real.log x ^ Asv)⁻¹ *
            (Real.log x ^ Asv * Real.log x ^ 2 * Real.exp (Real.log x ^ θ)) := by
          rw [mul_assoc (Real.log x ^ Asv), ← mul_assoc, inv_mul_cancel₀ hQ0.ne', one_mul]
      _ ≤ (Real.log x ^ Asv)⁻¹ * y := mul_le_mul_of_nonneg_left hQy (inv_nonneg.mpr hQ0.le)
      _ = y * (Real.log x ^ Asv)⁻¹ := mul_comm _ _
  exact bookkeeping _ (Real.log x) y |K1| |CP| (Rough.cZ w) (Real.exp (-(Real.log x ^ κ)))
    (Real.exp (Real.log x ^ θ)) (Real.log x ^ (-Asv)) (Real.log x ^ (-(Asv + 1)))
    hcardPS hLpos hy1' (abs_nonneg _) (abs_nonneg _) hcz0 hcz (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.rpow_nonneg hLpos.le _) hLL hA hB

end SqMarkedRange1437
