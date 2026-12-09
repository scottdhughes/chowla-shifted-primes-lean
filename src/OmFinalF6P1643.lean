import OmFinalPlan

/-!
# `OmFinalPlan.F6` from `OmFinal.ReindexPin` and `SqModel.VwBounds` (proof module, independent review)

NOTHING SUBMITTED. Local build only. Fresh namespace `OmFinalF6P1643`; imports `OmFinalPlan` only.

 theorem OmFinalF6P1643.f6 (hRI : OmFinal.ReindexPin) (hVB : SqModel.VwBounds) : OmFinalPlan.F6
 theorem OmFinalF6P1643.f6_r (hRI : OmFinal.ReindexPin) : OmFinalPlan.F6
 theorem OmFinalF6P1643.vwBounds_direct : SqModel.VwBounds

`f6` takes exactly the two `--uses` statements the plan header names for `F6`, in that order. `f6_r` is the same
proof with `VwBounds` discharged by `vwBounds_direct` (my own short proof), so it needs `ReindexPin` alone.

`F6` itself takes `OmegaSD.SDBody` and `Cof2Plan.PrimeBounds` as hypotheses inside its statement. The proof:

* `SDBody` at `R = (b + 3)/2` gives `C_S, X_0`; the second half of `PrimeBounds` gives `c(w) ≤ C_P log w` for
 `w ≥ 3` (`cZ_le_log`).
* For `x` large (`eventually_facts`): `x ≥ 3`, `L ≥ 1`, `y ≥ 2/(3 − b)`, `2 L³ ≤ x`. Then `a ≤ α ≤ b` gives
 `2 ≤ k ≤ R y`, the range of `SDBody`.
* `ReindexPin` at `a = 0`, `b = ⌊x⌋ − 2` writes `Π(w)` times the sum of `SDBody` (the odd `N ≤ ⌊x⌋` with
 `Ω(N) = k`; `N = 1` is absent since `Ω(1) = 0 < k`) as the `v_w`-sum over the odd `n ∈ (0, ⌊x⌋ − 2]` (`sd_eq`).
* `SV` is the same `v_w`-sum over the odd `n ∈ (⌊x/2^J⌋, ⌊x⌋]`. The two differ by the sum over `(⌊x⌋ − 2, ⌊x⌋]`
 minus the sum over `(0, ⌊x/2^J⌋]`; each term is in `[0, c(w)]` (`VwBounds`), so the difference is at most
 `(⌊x/2^J⌋ + 2) c(w) ≤ (x/L³ + 2) |C_P| L^{1/2} ≤ 2 |C_P| x L^{−5/2}` (`ends_le`; `log w ≤ L^{1/2}`,
 `2^J ≥ L³`, `2 L³ ≤ x`). No upper bound on `J` is used.
* `C = |C_S| + 2 |C_P|`, `x_0 = max(X_0, x_1)`.
-/

namespace OmFinalF6P1643

open Finset

/-- `c(w) ≤ C log w` for `w ≥ 3`, from the second half of `Cof2Plan.PrimeBounds`. -/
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

/-- `Π(w)` times the sum of `SDBody` up to `M ≥ 2` is the `v_w`-sum over the odd `n ∈ (0, M − 2]`
(`ReindexPin` at `a = 0`, `b = M − 2`, `g = 1_{Ω = k}`; the term `N = 1` is absent because `Ω(1) = 0 < k`). -/
theorem sd_eq (hRI : OmFinal.ReindexPin) (w : ℝ) (hw : 2 ≤ w) (k : ℕ) (hk : 1 ≤ k) (M : ℕ) (hM : 2 ≤ M) :
    OmegaSD.PiW w * ∑ N ∈ (Icc 1 M).filter
        (fun N : ℕ => Odd N ∧ ArithmeticFunction.cardFactors N = k), OmegaSD.hw w N =
      ∑ n ∈ (Ioc 0 (M - 2)).filter (fun n : ℕ => Odd n),
        (if ArithmeticFunction.cardFactors (n + 2) = k then SqModel.vw 2 w (n + 2) else 0) := by
  have h := hRI 0 (M - 2) w hw (fun N => if ArithmeticFunction.cardFactors N = k then (1 : ℂ) else 0)
  have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel hM
  rw [zero_add, hM2] at h
  have hL : ∑ n ∈ (Ioc 0 (M - 2)).filter (fun n : ℕ => Odd n),
      (if ArithmeticFunction.cardFactors (n + 2) = k then (1 : ℂ) else 0) *
        ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) =
      ((∑ n ∈ (Ioc 0 (M - 2)).filter (fun n : ℕ => Odd n),
        (if ArithmeticFunction.cardFactors (n + 2) = k then SqModel.vw 2 w (n + 2) else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    split_ifs <;> simp
  have hset : (Icc 1 M).filter (fun N : ℕ => Odd N ∧ ArithmeticFunction.cardFactors N = k) =
      ((Ioc 2 M).filter (fun N : ℕ => Odd N)).filter
        (fun N : ℕ => ArithmeticFunction.cardFactors N = k) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hodd, hk'⟩
      refine ⟨⟨⟨?_, h2⟩, hodd⟩, hk'⟩
      by_contra hN
      have hN2 : N ≤ 2 := by omega
      interval_cases N
      · rw [ArithmeticFunction.cardFactors_one] at hk'
        omega
      · exact absurd hodd (by decide)
    · rintro ⟨⟨⟨h1, h2⟩, hodd⟩, hk'⟩
      exact ⟨⟨by omega, h2⟩, hodd, hk'⟩
  have hR : ((OmegaSD.PiW w : ℝ) : ℂ) * ∑ N ∈ (Ioc 2 M).filter (fun N : ℕ => Odd N),
      (if ArithmeticFunction.cardFactors N = k then (1 : ℂ) else 0) * ((OmegaSD.hw w N : ℝ) : ℂ) =
      ((OmegaSD.PiW w * ∑ N ∈ (Icc 1 M).filter
        (fun N : ℕ => Odd N ∧ ArithmeticFunction.cardFactors N = k), OmegaSD.hw w N : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, hset]
    congr 1
    rw [Finset.sum_filter (s := (Ioc 2 M).filter (fun N : ℕ => Odd N))
      (fun N : ℕ => ArithmeticFunction.cardFactors N = k)]
    refine Finset.sum_congr rfl (fun N _ => ?_)
    split_ifs <;> simp
  rw [hL, hR] at h
  exact (Complex.ofReal_injective h).symm

/-- The ends: for `A ≤ B`, `2 ≤ B` and `0 ≤ F ≤ c`, the sums over `(A, B]` and over `(0, B − 2]` differ by at
most `(A + 2) c`. -/
theorem ends_le (F : ℕ → ℝ) (c : ℝ) (hF0 : ∀ n, 0 ≤ F n) (hFc : ∀ n, F n ≤ c) (A B : ℕ) (hAB : A ≤ B)
    (hB : 2 ≤ B) :
    |∑ n ∈ Ioc A B, F n - ∑ n ∈ Ioc 0 (B - 2), F n| ≤ ((A : ℝ) + 2) * c := by
  have h1 := Finset.sum_Ioc_consecutive F (Nat.zero_le A) hAB
  have h2 := Finset.sum_Ioc_consecutive F (Nat.zero_le (B - 2)) (Nat.sub_le B 2)
  have hdiff : ∑ n ∈ Ioc A B, F n - ∑ n ∈ Ioc 0 (B - 2), F n =
      ∑ n ∈ Ioc (B - 2) B, F n - ∑ n ∈ Ioc 0 A, F n := by linarith
  rw [hdiff]
  have hs1 : ∑ n ∈ Ioc (B - 2) B, F n ≤ 2 * c := by
    have := Finset.sum_le_card_nsmul (Ioc (B - 2) B) F c (fun n _ => hFc n)
    rw [Nat.card_Ioc, nsmul_eq_mul] at this
    have hB2 : B - (B - 2) = 2 := by omega
    rw [hB2] at this
    simpa using this
  have hs2 : ∑ n ∈ Ioc 0 A, F n ≤ (A : ℝ) * c := by
    have := Finset.sum_le_card_nsmul (Ioc 0 A) F c (fun n _ => hFc n)
    rw [Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero] at this
    exact this
  have hp1 : 0 ≤ ∑ n ∈ Ioc (B - 2) B, F n := Finset.sum_nonneg (fun n _ => hF0 n)
  have hp2 : 0 ≤ ∑ n ∈ Ioc 0 A, F n := Finset.sum_nonneg (fun n _ => hF0 n)
  have hc0 : 0 ≤ c := le_trans (hF0 0) (hFc 0)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  rw [abs_le]
  constructor <;> nlinarith

/-- The thresholds in `x`: `3 ≤ x`, `1 ≤ L`, `2/(3 − b) ≤ y`, `2 L³ ≤ x`. -/
theorem eventually_facts (b : ℝ) :
    ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      3 ≤ x ∧ 1 ≤ Real.log x ∧ 2 / (3 - b) ≤ Real.log (Real.log x) ∧ 2 * Real.log x ^ 3 ≤ x := by
  have e1 : ∀ᶠ x : ℝ in Filter.atTop, 3 ≤ x := Filter.eventually_ge_atTop 3
  have e2 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have e3 : ∀ᶠ x : ℝ in Filter.atTop, 2 / (3 - b) ≤ Real.log (Real.log x) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop _
  have e4 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x ^ 3‖ ≤ (1 / 2) * ‖id x‖ :=
    (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (by norm_num)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨x1, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hx1 x hx
  refine ⟨h1, h2, h3, ?_⟩
  have hL0 : 0 ≤ Real.log x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL0 3), id,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at h4
  linarith

/-- `L^{−5/2} = L^{1/2}/L³` for `L > 0`. -/
theorem rpow_neg_five_halves (L : ℝ) (hL : 0 < L) :
    L ^ (-(5 / 2 : ℝ)) = L ^ (1 / 2 : ℝ) / L ^ 3 := by
  rw [show (-(5 / 2 : ℝ)) = 1 / 2 - ((3 : ℕ) : ℝ) by norm_num, Real.rpow_sub hL, Real.rpow_natCast]

/-- `OmFinalPlan.F6`, exactly as frozen, from `OmFinal.ReindexPin` and `SqModel.VwBounds`. -/
theorem f6 (hRI : OmFinal.ReindexPin) (hVB : SqModel.VwBounds) : OmFinalPlan.F6 := by
  intro hSD hPB a b ha hab hb3
  obtain ⟨CS, X0, hS⟩ := hSD ((b + 3) / 2) (by linarith) (by linarith)
  obtain ⟨CP, hCP⟩ := cZ_le_log hPB
  obtain ⟨x1, hx1⟩ := eventually_facts b
  refine ⟨|CS| + 2 * |CP|, max X0 x1, ?_⟩
  intro x hx w hw3 hwe J hJ k hk1 hk2
  have hX0 : X0 ≤ x := le_trans (le_max_left _ _) hx
  obtain ⟨hx3, hL1, hy, hL3⟩ := hx1 x (le_trans (le_max_right _ _) hx)
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have h3b : 0 < 3 - b := by linarith
  have hypos : 0 < Real.log (Real.log x) := lt_of_lt_of_le (by positivity) hy
  -- `2 ≤ k ≤ R y`
  have hal : OmFinalPlan.al k x = ((k : ℝ) - 1) / Real.log (Real.log x) := rfl
  rw [hal] at hk1 hk2
  rw [hal]
  have hk1' : a * Real.log (Real.log x) ≤ (k : ℝ) - 1 := by rwa [le_div_iff₀ hypos] at hk1
  have hk2' : (k : ℝ) - 1 ≤ b * Real.log (Real.log x) := by rwa [div_le_iff₀ hypos] at hk2
  have hk2N : 2 ≤ k := by
    have h1k : (1 : ℝ) < k := by nlinarith
    have : 1 < k := by exact_mod_cast h1k
    omega
  have hy' : 2 ≤ Real.log (Real.log x) * (3 - b) := by rwa [div_le_iff₀ h3b] at hy
  have hkR : (k : ℝ) ≤ (b + 3) / 2 * Real.log (Real.log x) := by nlinarith
  -- `SDBody` at `X = x`
  have hSD' := hS x hX0 w hw3 k hk2N hkR
  -- the floors
  have hJpos : (0 : ℝ) < 2 ^ J := by positivity
  have hB : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hxJ : x / 2 ^ J ≤ x := div_le_self hxpos.le (one_le_pow₀ (by norm_num))
  have hAB : ⌊x / 2 ^ J⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hxJ
  have hA : (⌊x / 2 ^ J⌋₊ : ℝ) ≤ x / Real.log x ^ 3 := by
    have h1 : (⌊x / 2 ^ J⌋₊ : ℝ) ≤ x / 2 ^ J := Nat.floor_le (div_nonneg hxpos.le hJpos.le)
    have h2 : x / 2 ^ J ≤ x / Real.log x ^ 3 :=
      div_le_div_of_nonneg_left hxpos.le (pow_pos hLpos 3) hJ
    linarith
  -- the summand of `SV`, extended by `0` to the even `n`
  set F : ℕ → ℝ := fun n => if Odd n then
      (if ArithmeticFunction.cardFactors (n + 2) = k then SqModel.vw 2 w (n + 2) else 0) else 0 with hFdef
  have hF0 : ∀ n, 0 ≤ F n := by
    intro n
    simp only [hFdef]
    split_ifs
    · exact (hVB 2 w (n + 2)).1
    · exact le_refl 0
    · exact le_refl 0
  have hcZ0 : 0 ≤ Rough.cZ w := le_trans (hVB 2 w 0).1 (hVB 2 w 0).2
  have hFc : ∀ n, F n ≤ Rough.cZ w := by
    intro n
    simp only [hFdef]
    split_ifs
    · exact (hVB 2 w (n + 2)).2
    · exact hcZ0
    · exact hcZ0
  have hSV : OmFinalPlan.SV x w J k = ∑ n ∈ Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊, F n := by
    unfold OmFinalPlan.SV
    rw [Finset.sum_filter]
  have hT : OmegaSD.PiW w * ∑ N ∈ (Icc 1 ⌊x⌋₊).filter
        (fun N : ℕ => Odd N ∧ ArithmeticFunction.cardFactors N = k), OmegaSD.hw w N =
      ∑ n ∈ Ioc 0 (⌊x⌋₊ - 2), F n := by
    rw [sd_eq hRI w (by linarith) k (by omega) ⌊x⌋₊ hB, Finset.sum_filter]
  have hends := ends_le F (Rough.cZ w) hF0 hFc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊ hAB hB
  rw [← hSV, ← hT] at hends
  -- `c(w) ≤ |C_P| L^{1/2}`
  have hwpos : 0 < w := by linarith
  have hlogw0 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have hlogw : Real.log w ≤ Real.log x ^ (1 / 2 : ℝ) := by
    have := Real.log_le_log hwpos hwe
    rwa [Real.log_exp] at this
  have hs0 : 0 ≤ Real.log x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hLpos.le _
  have hcZ : Rough.cZ w ≤ |CP| * Real.log x ^ (1 / 2 : ℝ) :=
    calc Rough.cZ w ≤ CP * Real.log w := hCP w hw3
      _ ≤ |CP| * Real.log w := mul_le_mul_of_nonneg_right (le_abs_self _) hlogw0
      _ ≤ |CP| * Real.log x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hlogw (abs_nonneg _)
  -- `(⌊x/2^J⌋ + 2) c(w) ≤ 2 |C_P| x L^{−5/2}`
  have hL30 : 0 < Real.log x ^ 3 := pow_pos hLpos 3
  have hpow : ((⌊x / 2 ^ J⌋₊ : ℝ) + 2) * Rough.cZ w ≤ 2 * |CP| * (x * Real.log x ^ (-(5 / 2 : ℝ))) := by
    rw [rpow_neg_five_halves (Real.log x) hLpos]
    have hA0 : (0 : ℝ) ≤ ⌊x / 2 ^ J⌋₊ := Nat.cast_nonneg _
    have hP0 : 0 ≤ |CP| := abs_nonneg _
    have hstep1 : ((⌊x / 2 ^ J⌋₊ : ℝ) + 2) * Rough.cZ w ≤
        (x / Real.log x ^ 3 + 2) * (|CP| * Real.log x ^ (1 / 2 : ℝ)) := by
      apply mul_le_mul (by linarith) hcZ hcZ0 (by positivity)
    have hstep2 : (x / Real.log x ^ 3 + 2) * (|CP| * Real.log x ^ (1 / 2 : ℝ)) ≤
        2 * |CP| * (x * (Real.log x ^ (1 / 2 : ℝ) / Real.log x ^ 3)) := by
      have hq : 2 ≤ x / Real.log x ^ 3 := by rw [le_div_iff₀ hL30]; linarith
      have e1 : (x / Real.log x ^ 3 + 2) * (|CP| * Real.log x ^ (1 / 2 : ℝ)) =
          |CP| * Real.log x ^ (1 / 2 : ℝ) * (x / Real.log x ^ 3 + 2) := by ring
      have e2 : 2 * |CP| * (x * (Real.log x ^ (1 / 2 : ℝ) / Real.log x ^ 3)) =
          |CP| * Real.log x ^ (1 / 2 : ℝ) * (2 * (x / Real.log x ^ 3)) := by ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP0 hs0)
    linarith
  -- the error of `SDBody` is nonnegative, and `C_S ≤ C`
  have hfac0 : 0 ≤ Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ) := by positivity
  have hE0 : 0 ≤ (k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w := by positivity
  have hQ0 : 0 ≤ (x / Real.log x) * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
      ((k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w) := by positivity
  have hX0' : 0 ≤ x * Real.log x ^ (-(5 / 2 : ℝ)) := mul_nonneg hxpos.le (Real.rpow_nonneg hLpos.le _)
  have hCS : CS * (x / Real.log x) * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
      ((k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w) ≤
      (|CS| + 2 * |CP|) * (x / Real.log x) *
        (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        ((k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w) := by
    have e1 : CS * (x / Real.log x) * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        ((k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w) =
        CS * ((x / Real.log x) * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        ((k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w)) := by ring
    have e2 : (|CS| + 2 * |CP|) * (x / Real.log x) *
        (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        ((k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w) =
        (|CS| + 2 * |CP|) * ((x / Real.log x) * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        ((k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w)) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ hQ0
    have := le_abs_self CS
    have := abs_nonneg CP
    linarith
  have hCP2 : 2 * |CP| * (x * Real.log x ^ (-(5 / 2 : ℝ))) ≤
      (|CS| + 2 * |CP|) * x * Real.log x ^ (-(5 / 2 : ℝ)) := by
    rw [mul_assoc (|CS| + 2 * |CP|)]
    apply mul_le_mul_of_nonneg_right _ hX0'
    have := abs_nonneg CS
    linarith
  -- assemble
  have htri := abs_sub_le (OmFinalPlan.SV x w J k)
    (OmegaSD.PiW w * ∑ N ∈ (Icc 1 ⌊x⌋₊).filter
        (fun N : ℕ => Odd N ∧ ArithmeticFunction.cardFactors N = k), OmegaSD.hw w N)
    (x / Real.log x * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
      (OmegaSD.Gw w (((k : ℝ) - 1) / Real.log (Real.log x)) /
        Real.Gamma (1 + ((k : ℝ) - 1) / Real.log (Real.log x))))
  linarith

/-- `SqModel.VwBounds`, proved directly (a short proof of my own, not the top-level audit's): every factor
`1 − 1/(p − 1)` of `v_w` has `p ≥ 3` (`p ∤ 2|ν|` excludes `p = 2`), so it lies in `[0, 1]`, and `c(w) ≥ 0`. -/
theorem vwBounds_direct : SqModel.VwBounds := by
  intro ν w N
  have hcZ0 : 0 ≤ Rough.cZ w := by
    unfold Rough.cZ
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    exact div_nonneg (by linarith) (by linarith)
  have hfac : ∀ p ∈ (Icc 1 ⌊w⌋₊).filter
      (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ N),
      0 ≤ (1 - 1 / ((p : ℝ) - 1)) ∧ (1 - 1 / ((p : ℝ) - 1)) ≤ 1 := by
    intro p hp
    have hm := (Finset.mem_filter.mp hp).2
    have hpp : p.Prime := hm.1
    have hp2 : ¬ p ∣ 2 * ν.natAbs := hm.2.1
    have hne : p ≠ 2 := by
      rintro rfl
      exact hp2 (Dvd.intro _ rfl)
    have hp3 : 3 ≤ p := by
      have := hpp.two_le
      omega
    have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    constructor
    · rw [sub_nonneg, div_le_one hpos]
      linarith
    · have : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
      linarith
  have hP0 := Finset.prod_nonneg (fun p hp => (hfac p hp).1)
  have hP1 := Finset.prod_le_one₀ (fun p hp => (hfac p hp).1) (fun p hp => (hfac p hp).2)
  unfold SqModel.vw
  constructor
  · exact mul_nonneg hcZ0 hP0
  · calc Rough.cZ w * _ ≤ Rough.cZ w * 1 := mul_le_mul_of_nonneg_left hP1 hcZ0
      _ = Rough.cZ w := mul_one _

/-- `OmFinalPlan.F6`, exactly as frozen, from `OmFinal.ReindexPin` alone (`VwBounds` proved above). -/
theorem f6_r (hRI : OmFinal.ReindexPin) : OmFinalPlan.F6 := f6 hRI vwBounds_direct

end OmFinalF6P1643
