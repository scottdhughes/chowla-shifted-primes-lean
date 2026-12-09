import WCramPlan
import MobPlan

/-!
# Step (3) of the top-level audit's route: `WCPlan.MarkedBound` (node n54), unit

`WCMarkedBound1278.markedBound_of` derives the frozen `WCPlan.MarkedBound` (WCramPlan.lean, sha256 ab2d0338...)
from the frozen statements, in this order of hypotheses:
`WCPlan.MarkedTerm` (n53), `WCPlan.CZLog` (n60), `WPlan.DCFacts` (n62), `WPlan.AmpW` (n64),
`WPlan.CoeffBounds` (n65), `WPlan.TwiceDiv` (n72), `MobPlan.AmpBridge` (n75), `MobPlan.BandProduct`.
Fresh namespace; no pack file is imported (only the frozen `WCramPlan` and `MobPlan`).

Route (generalises `CramerPlan.MarkedBound`, draft MarkedBoundDraft of Cramer, with the weighted pieces
of `WRootW1234.one_selected_set_W` of WMob). `N = fa n + nu`, `L = log x`.
* `MobPlan.AmpBridge` (i): `1_{varpi(N) >= K0} = sum_{|T| = K0} F_T(N)`; (v): every `T` is carried by some `X`.
* `WPlan.AmpW` (a): `f(N) F_T(N) = Fb_T(N)` when no prime of a band of `T` divides `N` twice;
 (b): otherwise `|f(N) F_T(N) - Fb_T(N)| <= (1 + C^K0) d_C(N)` (`N >= 1` on the range);
 (c): `|f rho_T| <= d_C` on `h >= 1`.
* `WPlan.CoeffBounds` (i), `WPlan.DCFacts` (iii): `xi = f 1_prime` has the same `sig` as `f`, and
 `|xi(p)| <= d_C(p) = C` at every natural `p`.
* `WCPlan.MarkedTerm` at `Asv = 1`; its `B` (chosen after `C` only) is the `B` here: each `Fb_T`-sum is at most
 `K1 y L^(-1)`.
* `WCPlan.CZLog`: `|Lambda - Lambda_w|(n) <= log(2x) + cZ(w) <= (2 + D) L`, since `w <= exp(L^(1/2)) <= e^L`.
* `WPlan.TwiceDiv` (from `Trunc.DCMoment`): `sum_{bad n} d_C(N) <= Kt y exp(-L^kappa/3)`, and
 `L^2 exp(-L^kappa/3) <= 1` for large `x`.
* `MobPlan.BandProduct` (from `Mob.VThree`): `#{T : |T| = K0} <= (N_* + 1)^K0 <= L^eps`; the first inequality is
 `card_K_sets` below.
Constant: `K = |K1| + (2 + max D 0) (1 + C^K0) |Kt|`.
-/

open Finset
open Classical

namespace WCMarkedBound1278

lemma cZ_pos (w : ℝ) : 0 < Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by
    have := (Finset.mem_filter.mp hp).2.two_le
    exact_mod_cast this
  apply div_pos <;> linarith

lemma Lw_nonneg (w : ℝ) (n : ℕ) : 0 ≤ Cof2.Lw w n := by
  unfold Cof2.Lw
  apply mul_nonneg (cZ_pos w).le
  unfold ArcsMS.RZ; split_ifs <;> norm_num

lemma Lw_le (w : ℝ) (n : ℕ) : Cof2.Lw w n ≤ Rough.cZ w := by
  unfold Cof2.Lw
  have h1 : ArcsMS.RZ w n ≤ 1 := by unfold ArcsMS.RZ; split_ifs <;> norm_num
  calc Rough.cZ w * ArcsMS.RZ w n ≤ Rough.cZ w * 1 := mul_le_mul_of_nonneg_left h1 (cZ_pos w).le
    _ = Rough.cZ w := by ring

/-- `#{T ⊆ Fin N : |T| = K} = binom(N, K) ≤ (N + 1)^K`. -/
lemma card_K_sets (N K : ℕ) : ((univ : Finset (Fin N)).powersetCard K).card ≤ (N + 1) ^ K := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  exact (Nat.choose_le_pow N K).trans (Nat.pow_le_pow_left (Nat.le_succ N) K)

/-- The abstract step for unbounded coefficients: `g = ∑_T F_T` on `I`; `F_T = Fb_T` where `good`; elsewhere
`‖F_T - Fb_T‖ ≤ A wt`; `|d| ≤ M`; each `∑ d Fb_T` is at most `E1` and each `∑_{not good} wt` at most `E2`. -/
lemma core {ι : Type*} (I : Finset ℕ) (PS : Finset ι) (d : ℕ → ℝ) (g : ℕ → ℂ) (F Fb : ι → ℕ → ℂ)
    (good : ι → ℕ → Prop) (wt : ℕ → ℝ) (M A E1 E2 : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hg : ∀ n ∈ I, g n = ∑ T ∈ PS, F T n)
    (hgood : ∀ T ∈ PS, ∀ n ∈ I, good T n → F T n = Fb T n)
    (hdiff : ∀ T ∈ PS, ∀ n ∈ I, ¬ good T n → ‖F T n - Fb T n‖ ≤ A * wt n)
    (hd : ∀ n ∈ I, |d n| ≤ M)
    (h1 : ∀ T ∈ PS, ‖∑ n ∈ I, ((d n : ℝ) : ℂ) * Fb T n‖ ≤ E1)
    (hbad : ∀ T ∈ PS, ∑ n ∈ I.filter (fun n => ¬ good T n), wt n ≤ E2) :
    ‖∑ n ∈ I, ((d n : ℝ) : ℂ) * g n‖ ≤ (PS.card : ℝ) * (E1 + M * A * E2) := by
  have hsum : ∑ n ∈ I, ((d n : ℝ) : ℂ) * g n = ∑ T ∈ PS, (∑ n ∈ I, ((d n : ℝ) : ℂ) * Fb T n +
      ∑ n ∈ I, ((d n : ℝ) : ℂ) * (F T n - Fb T n)) := by
    rw [Finset.sum_congr rfl (fun n hn => by rw [hg n hn, Finset.mul_sum])]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hsum]
  refine le_trans (norm_sum_le _ _) ?_
  have hT : ∀ T ∈ PS, ‖∑ n ∈ I, ((d n : ℝ) : ℂ) * Fb T n +
      ∑ n ∈ I, ((d n : ℝ) : ℂ) * (F T n - Fb T n)‖ ≤ E1 + M * A * E2 := by
    intro T hT
    refine le_trans (norm_add_le _ _) ?_
    have h2 : ‖∑ n ∈ I, ((d n : ℝ) : ℂ) * (F T n - Fb T n)‖ ≤ M * A * E2 := by
      refine le_trans (norm_sum_le _ _) ?_
      rw [← Finset.sum_filter_add_sum_filter_not I (fun n => good T n)]
      have hz : ∑ n ∈ I.filter (fun n => good T n), ‖((d n : ℝ) : ℂ) * (F T n - Fb T n)‖ = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        obtain ⟨hnI, hgn⟩ := Finset.mem_filter.mp hn
        rw [hgood T hT n hnI hgn, sub_self, mul_zero, norm_zero]
      rw [hz, zero_add]
      calc ∑ n ∈ I.filter (fun n => ¬ good T n), ‖((d n : ℝ) : ℂ) * (F T n - Fb T n)‖
          ≤ ∑ n ∈ I.filter (fun n => ¬ good T n), M * A * wt n := by
            apply Finset.sum_le_sum
            intro n hn
            obtain ⟨hnI, hgn⟩ := Finset.mem_filter.mp hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc |d n| * ‖F T n - Fb T n‖ ≤ M * (A * wt n) :=
                  mul_le_mul (hd n hnI) (hdiff T hT n hnI hgn) (norm_nonneg _) hM
              _ = M * A * wt n := by ring
        _ = M * A * ∑ n ∈ I.filter (fun n => ¬ good T n), wt n := by rw [Finset.mul_sum]
        _ ≤ M * A * E2 := mul_le_mul_of_nonneg_left (hbad T hT) (mul_nonneg hM hA)
    linarith [h1 T hT]
  calc _ ≤ ∑ T ∈ PS, (E1 + M * A * E2) := Finset.sum_le_sum hT
    _ = (PS.card : ℝ) * (E1 + M * A * E2) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The thresholds in `x`: `e^2 ≤ x`, `A ≤ x^{1/2}/2` and `L^2 exp(-L^κ/3) ≤ 1`. -/
lemma eventually_facts (κ A : ℝ) (hκ : 0 < κ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → Real.exp 2 ≤ x ∧ A ≤ x ^ (1 / 2 : ℝ) / 2 ∧
      Real.log x ^ (2:ℝ) * Real.exp (-(Real.log x ^ κ) / 3) ≤ 1 := by
  have ha : ∀ᶠ t : ℝ in Filter.atTop, Real.log t ≤ (1 / 6) * t ^ κ := by
    have h := (isLittleO_log_rpow_atTop hκ).bound (by norm_num : (0:ℝ) < 1 / 6)
    filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with t ht ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at ht
    exact ht
  have hd : ∀ᶠ x in Filter.atTop, 2 * A ≤ x ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).eventually_ge_atTop _
  have ha' := Real.tendsto_log_atTop.eventually ha
  have hall := (ha'.and hd).and (Filter.eventually_ge_atTop (Real.exp 2))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hall
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨⟨hax, hdx⟩, hex⟩ := hX x hx
  have hL2 : 2 ≤ Real.log x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hex
  have hLpos : 0 < Real.log x := by linarith
  refine ⟨hex, by linarith, ?_⟩
  have hL2' : Real.log x ^ (2:ℝ) = Real.exp (Real.log (Real.log x) * 2) :=
    Real.rpow_def_of_pos hLpos _
  rw [hL2', ← Real.exp_add, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by linarith)

theorem markedBound_of (hMT : WCPlan.MarkedTerm) (hCZ : WCPlan.CZLog) (hDC : WPlan.DCFacts)
    (hAW : WPlan.AmpW) (hCB : WPlan.CoeffBounds) (hTD : WPlan.TwiceDiv)
    (hAB : MobPlan.AmpBridge) (hBP : MobPlan.BandProduct) : WCPlan.MarkedBound := by
  intro hBody2 hDCM hV C hC
  obtain ⟨B, hB⟩ := hMT hBody2 C hC 1 one_pos
  obtain ⟨D, hD⟩ := hCZ
  refine ⟨B, ?_⟩
  intro c κ θ θ' ε fa hc hκ hκθ hθθ' hcon hε hfa
  have hθ0 : 0 < θ := lt_trans hκ hκθ
  have hθ'0 : 0 < θ' := lt_trans hθ0 hθθ'
  have hκ1 : κ < 1 := by linarith
  have hθ1 : θ < 1 := by linarith
  have hc1 : (1:ℝ) ≤ c := by linarith
  obtain ⟨K0, hK0, hK⟩ := hB c κ θ θ' fa hc hκ hθ0 hθθ' hcon hfa
  refine ⟨K0, hK0, ?_⟩
  intro ν hν
  obtain ⟨K1, x1, h1⟩ := hK ν hν
  obtain ⟨Kt, xt, ht⟩ := hTD hDCM C fa ν κ θ c hC hfa hκ hκ1 hθ1 hc1
  obtain ⟨Cb, xb, hbp⟩ := hBP hV c κ θ hc hκ hκθ K0 ε hε
  obtain ⟨X0, hX0⟩ := eventually_facts κ (|(ν:ℝ)|) hκ
  set D' : ℝ := max D 0 with hD'
  have hD'0 : 0 ≤ D' := le_max_right _ _
  refine ⟨|K1| + (2 + D') * (1 + (C:ℝ) ^ K0) * |Kt|, max (max x1 xt) (max xb X0), ?_⟩
  intro x hx y hy1 hy2 f w hf hfb hw1 hw2
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxt : xt ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxb : xb ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hX0' : X0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxe, hνx, hfac⟩ := hX0 x hX0'
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have he2 : (1:ℝ) < Real.exp 2 := by have := Real.add_one_le_exp (2:ℝ); linarith
  have hx1' : (1:ℝ) < x := lt_of_lt_of_le he2 hxe
  have hL2 : 2 ≤ Real.log x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hνy : |(ν:ℝ)| ≤ y := le_trans hνx hy1
  have hy0 : 0 ≤ y := le_trans (abs_nonneg _) hνy
  -- the weight `|Λ - Λ_w| ≤ (2 + D') L` (CZLog: `w ≤ exp(L^{1/2}) ≤ e^L`)
  have hwe : w ≤ Real.exp (Real.log x) := by
    refine le_trans hw2 (Real.exp_le_exp.mpr ?_)
    calc Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = Real.log x := Real.rpow_one _
  have hcz : Rough.cZ w ≤ D' * Real.log x :=
    le_trans (hD (Real.log x) w hL1 hwe) (mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le)
  have hd : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      |ArithmeticFunction.vonMangoldt n - Cof2.Lw w n| ≤ (2 + D') * Real.log x := by
    intro n hn
    have hn2 : n ≤ ⌊2 * y⌋₊ := (Finset.mem_Ioc.mp hn).2
    have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
    have hnr : (n:ℝ) ≤ 2 * x :=
      le_trans (le_trans (Nat.cast_le.mpr hn2) (Nat.floor_le (by linarith))) (by linarith)
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log x := by
      refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
      have h1' : Real.log (n:ℝ) ≤ Real.log (2 * x) :=
        Real.log_le_log (by exact_mod_cast hnpos) hnr
      have h2' : Real.log (2 * x) = Real.log 2 + Real.log x :=
        Real.log_mul (by norm_num) hxpos.ne'
      have h3' : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      linarith
    have hLw0 := Lw_nonneg w n
    have hLw := Lw_le w n
    have hCzL : 0 ≤ D' * Real.log x := mul_nonneg hD'0 hLpos.le
    have e : (2 + D') * Real.log x = 2 * Real.log x + D' * Real.log x := by ring
    rw [e, abs_le]; constructor <;> linarith
  -- the bands: a `Dirty.Data` for every `T` (AmpBridge (v))
  have hv := hAB.2.2.2.2 x κ θ c hx1' hκ hc1
  choose Xof hXof using fun T => (hv.2.2.2 T).1
  set PS := (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0 with hPS
  have hcardPS : (PS.card : ℝ) ≤ Real.log x ^ ε := by
    have h1' := card_K_sets (MobPlan.Nstar x κ θ c) K0
    have h2' := (hbp x hxb).2.2.1
    calc (PS.card : ℝ) ≤ (((MobPlan.Nstar x κ θ c + 1) ^ K0 : ℕ) : ℝ) := by exact_mod_cast h1'
      _ = ((MobPlan.Nstar x κ θ c : ℝ) + 1) ^ K0 := by push_cast; ring
      _ ≤ _ := h2'
  -- `𝔞n + ν ≥ 1` on the range, and `𝔞⌊y⌋ + ν ≥ 0`
  have hpos_n : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, 0 < (fa : ℤ) * (n : ℤ) + ν := by
    intro n hn
    have hn1 : ⌊y⌋₊ < n := (Finset.mem_Ioc.mp hn).1
    have hyn : y < (n : ℝ) := (Nat.floor_lt hy0).mp hn1
    have hνabs : -(ν:ℝ) ≤ |(ν:ℝ)| := neg_le_abs _
    have hfa' : (1:ℝ) ≤ (fa:ℝ) := by exact_mod_cast hfa
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have : (0:ℝ) < (fa:ℝ) * (n:ℝ) + (ν:ℝ) := by nlinarith
    exact_mod_cast this
  have hNpos : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, 1 ≤ ((fa : ℤ) * (n : ℤ) + ν).toNat := by
    intro n hn
    have := hpos_n n hn
    omega
  have h0 : 0 ≤ (fa : ℤ) * ((⌊y⌋₊ : ℕ) : ℤ) + ν := by
    have hfl : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
    have hνabs : -(ν:ℝ) ≤ |(ν:ℝ)| := neg_le_abs _
    have hfa' : (1:ℝ) ≤ (fa:ℝ) := by exact_mod_cast hfa
    have hfl0 : (0:ℝ) ≤ (⌊y⌋₊ : ℝ) := Nat.cast_nonneg _
    have h' : (0:ℝ) < (fa:ℝ) * (⌊y⌋₊ : ℝ) + (ν:ℝ) + 1 := by nlinarith
    have h'' : (0:ℤ) < (fa : ℤ) * ((⌊y⌋₊ : ℕ) : ℤ) + ν + 1 := by exact_mod_cast h'
    omega
  -- lem:amp (i) on each `n` (AmpBridge (i))
  have hg : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) then
        Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) else 0) =
      ∑ T ∈ PS, f (((fa : ℤ) * (n : ℤ) + ν).toNat) *
        ((Amp.F (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ) := by
    intro n hn
    have hat : Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) = f (((fa : ℤ) * (n : ℤ) + ν).toNat) := by
      unfold Mob.atInt; rw [if_pos (hpos_n n hn)]
    rw [hat, ← Finset.mul_sum]
    have h := hAB.1 x κ θ c hx1'.le hc1 K0 hK0 (((fa : ℤ) * (n : ℤ) + ν).toNat)
    rw [← hPS] at h
    by_cases hk : K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat)
    · rw [if_pos hk] at h
      rw [if_pos hk]
      have e : (∑ T ∈ PS, ((Amp.F (MobPlan.bands x κ θ c) T
          (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ)) = 1 := by
        rw [← Rat.cast_sum, ← h, Rat.cast_one]
      rw [e, mul_one]
    · rw [if_neg hk] at h
      rw [if_neg hk]
      have e : (∑ T ∈ PS, ((Amp.F (MobPlan.bands x κ θ c) T
          (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ)) = 0 := by
        rw [← Rat.cast_sum, ← h, Rat.cast_zero]
      rw [e, mul_zero]
  -- AmpW (a): the identity where no band prime of `T` divides `N` twice
  have hgood : ∀ T ∈ PS, ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) →
      f (((fa : ℤ) * (n : ℤ) + ν).toNat) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ) =
        TypeI.Fb (Xof T) (EngineEnd.sig f) (MobPlan.gamT x κ θ c T f)
          (((fa : ℤ) * (n : ℤ) + ν).toNat) := by
    intro T hT n _ hns
    have hT1 : 1 ≤ T.card := by rw [(Finset.mem_powersetCard.mp hT).2]; exact hK0
    exact hAW.1 x κ θ c hx1'.le hc1 T (Xof T) hT1 (hXof T) f hf _ hns
  -- AmpW (b): the difference elsewhere
  have hdiff : ∀ T ∈ PS, ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) →
      ‖f (((fa : ℤ) * (n : ℤ) + ν).toNat) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ) -
        TypeI.Fb (Xof T) (EngineEnd.sig f) (MobPlan.gamT x κ θ c T f)
          (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
        (1 + (C : ℝ) ^ K0) * (TypeI.tau C (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℝ) := by
    intro T hT n hn _
    have hTc : T.card = K0 := (Finset.mem_powersetCard.mp hT).2
    have hT1 : 1 ≤ T.card := by rw [hTc]; exact hK0
    have h := hAW.2.1 x κ θ c hx1'.le hc1 T (Xof T) hT1 (hXof T) C f hC hfb _ (hNpos n hn)
    rw [hTc] at h
    exact h
  -- MarkedTerm at `Asv = 1` on each `T`, with `ξ = f 1_{prime}` (CoeffBounds (i), DCFacts (iii), AmpW (c))
  have hMT' : ∀ T ∈ PS, ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
        TypeI.Fb (Xof T) (EngineEnd.sig f) (MobPlan.gamT x κ θ c T f)
          (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤ |K1| * y * Real.log x ^ (-(1:ℝ)) := by
    intro T hT
    have hTc : T.card = K0 := (Finset.mem_powersetCard.mp hT).2
    have hξ : ∀ p : ℕ, ‖(if p.Prime then f p else 0)‖ ≤ (C : ℝ) := by
      intro p
      by_cases hp : p.Prime
      · rw [if_pos hp]
        have := hfb p hp.one_lt.le
        rw [hDC.2.2.1 C p hp] at this
        exact this
      · rw [if_neg hp, norm_zero]
        exact Nat.cast_nonneg C
    have hγ : ∀ h : ℕ, 0 < h → ‖MobPlan.gamT x κ θ c T f h‖ ≤ (TypeI.tau C h : ℝ) :=
      fun h hh => hAW.2.2 x κ θ c T f (fun n => (TypeI.tau C n : ℝ)) hfb h hh
    have h := h1 x hx1 y hy1 hy2 T (Xof T) hTc (hXof T)
      (fun p : ℕ => if p.Prime then f p else 0) (MobPlan.gamT x κ θ c T f) w hξ hγ hw1 hw2
    rw [hCB.1 f] at h
    refine le_trans h ?_
    have hp : 0 ≤ y * Real.log x ^ (-(1:ℝ)) := mul_nonneg hy0 (Real.rpow_nonneg hLpos.le _)
    calc K1 * y * Real.log x ^ (-(1:ℝ)) = K1 * (y * Real.log x ^ (-(1:ℝ))) := by ring
      _ ≤ |K1| * (y * Real.log x ^ (-(1:ℝ))) := mul_le_mul_of_nonneg_right (le_abs_self _) hp
      _ = |K1| * y * Real.log x ^ (-(1:ℝ)) := by ring
  -- TwiceDiv: the `d_C` mass of the `n` with a band prime of `T` dividing `N` twice
  have hbad : ∀ T ∈ PS, ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
        ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat)),
      (TypeI.tau C (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℝ) ≤
        |Kt| * y * Real.exp (-(Real.log x ^ κ) / 3) := by
    intro T _
    refine le_trans (ht x hxt T y hy1 hy2 h0) ?_
    have hp : 0 ≤ y * Real.exp (-(Real.log x ^ κ) / 3) := mul_nonneg hy0 (Real.exp_pos _).le
    calc Kt * y * Real.exp (-(Real.log x ^ κ) / 3)
        = Kt * (y * Real.exp (-(Real.log x ^ κ) / 3)) := by ring
      _ ≤ |Kt| * (y * Real.exp (-(Real.log x ^ κ) / 3)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hp
      _ = |Kt| * y * Real.exp (-(Real.log x ^ κ) / 3) := by ring
  have hM0 : 0 ≤ (2 + D') * Real.log x := mul_nonneg (by linarith) hLpos.le
  have hA0 : 0 ≤ 1 + (C : ℝ) ^ K0 := by positivity
  have hmain := core (Ioc ⌊y⌋₊ ⌊2 * y⌋₊) PS
    (fun n => ArithmeticFunction.vonMangoldt n - Cof2.Lw w n)
    (fun n => if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) then
        Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) else 0)
    (fun T n => f (((fa : ℤ) * (n : ℤ) + ν).toNat) *
        ((Amp.F (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ))
    (fun T n => TypeI.Fb (Xof T) (EngineEnd.sig f) (MobPlan.gamT x κ θ c T f)
        (((fa : ℤ) * (n : ℤ) + ν).toNat))
    (fun T n => Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat))
    (fun n => (TypeI.tau C (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℝ))
    ((2 + D') * Real.log x) (1 + (C : ℝ) ^ K0) (|K1| * y * Real.log x ^ (-(1:ℝ)))
    (|Kt| * y * Real.exp (-(Real.log x ^ κ) / 3))
    hM0 hA0 hg hgood hdiff hd hMT' hbad
  refine le_trans hmain ?_
  -- the bookkeeping: `L exp(-L^κ/3) ≤ L^{-1}`, then `#PS ≤ L^ε`
  have hLe : Real.log x * Real.exp (-(Real.log x ^ κ) / 3) ≤ Real.log x ^ (-(1:ℝ)) := by
    have e1 : Real.log x ^ (-(1:ℝ)) * Real.log x ^ (2:ℝ) = Real.log x := by
      rw [← Real.rpow_add hLpos]; norm_num
    calc Real.log x * Real.exp (-(Real.log x ^ κ) / 3)
        = Real.log x ^ (-(1:ℝ)) * (Real.log x ^ (2:ℝ) * Real.exp (-(Real.log x ^ κ) / 3)) := by
          rw [← mul_assoc, e1]
      _ ≤ Real.log x ^ (-(1:ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hfac (Real.rpow_nonneg hLpos.le _)
      _ = Real.log x ^ (-(1:ℝ)) := mul_one _
  have hKt : 0 ≤ |Kt| := abs_nonneg _
  have hc0 : 0 ≤ (2 + D') * (1 + (C:ℝ) ^ K0) * |Kt| * y :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hA0) hKt) hy0
  have hE1 : 0 ≤ |K1| * y * Real.log x ^ (-(1:ℝ)) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hy0) (Real.rpow_nonneg hLpos.le _)
  have hE2 : 0 ≤ |Kt| * y * Real.exp (-(Real.log x ^ κ) / 3) :=
    mul_nonneg (mul_nonneg hKt hy0) (Real.exp_pos _).le
  have hinner : 0 ≤ |K1| * y * Real.log x ^ (-(1:ℝ)) +
      (2 + D') * Real.log x * (1 + (C : ℝ) ^ K0) * (|Kt| * y * Real.exp (-(Real.log x ^ κ) / 3)) :=
    add_nonneg hE1 (mul_nonneg (mul_nonneg hM0 hA0) hE2)
  have hstep : |K1| * y * Real.log x ^ (-(1:ℝ)) +
      (2 + D') * Real.log x * (1 + (C : ℝ) ^ K0) * (|Kt| * y * Real.exp (-(Real.log x ^ κ) / 3)) ≤
      (|K1| + (2 + D') * (1 + (C:ℝ) ^ K0) * |Kt|) * y * Real.log x ^ (-(1:ℝ)) := by
    calc |K1| * y * Real.log x ^ (-(1:ℝ)) +
        (2 + D') * Real.log x * (1 + (C : ℝ) ^ K0) * (|Kt| * y * Real.exp (-(Real.log x ^ κ) / 3))
        = |K1| * y * Real.log x ^ (-(1:ℝ)) + (2 + D') * (1 + (C:ℝ) ^ K0) * |Kt| * y *
            (Real.log x * Real.exp (-(Real.log x ^ κ) / 3)) := by ring
      _ ≤ |K1| * y * Real.log x ^ (-(1:ℝ)) + (2 + D') * (1 + (C:ℝ) ^ K0) * |Kt| * y *
            Real.log x ^ (-(1:ℝ)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hLe hc0)
      _ = (|K1| + (2 + D') * (1 + (C:ℝ) ^ K0) * |Kt|) * y * Real.log x ^ (-(1:ℝ)) := by ring
  have hK0' : 0 ≤ (|K1| + (2 + D') * (1 + (C:ℝ) ^ K0) * |Kt|) * y * Real.log x ^ (-(1:ℝ)) :=
    le_trans hinner hstep
  calc (PS.card : ℝ) * (|K1| * y * Real.log x ^ (-(1:ℝ)) +
        (2 + D') * Real.log x * (1 + (C : ℝ) ^ K0) * (|Kt| * y * Real.exp (-(Real.log x ^ κ) / 3)))
      ≤ Real.log x ^ ε * (|K1| * y * Real.log x ^ (-(1:ℝ)) +
        (2 + D') * Real.log x * (1 + (C : ℝ) ^ K0) * (|Kt| * y * Real.exp (-(Real.log x ^ κ) / 3))) :=
        mul_le_mul_of_nonneg_right hcardPS hinner
    _ ≤ Real.log x ^ ε * ((|K1| + (2 + D') * (1 + (C:ℝ) ^ K0) * |Kt|) * y * Real.log x ^ (-(1:ℝ))) :=
        mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hLpos.le _)
    _ = (|K1| + (2 + D') * (1 + (C:ℝ) ^ K0) * |Kt|) * y * (Real.log x ^ ε * Real.log x ^ (-(1:ℝ))) := by
        ring
    _ = (|K1| + (2 + D') * (1 + (C:ℝ) ^ K0) * |Kt|) * y * Real.log x ^ (-1 + ε) := by
        rw [← Real.rpow_add hLpos, add_comm ε]

end WCMarkedBound1278
