import TruncPlan

namespace TruncRootTools1220
open Finset Dirty TruncPlan

theorem separation {k : ℕ} (w : Fin k → ℝ) (c : ℝ) (hc : 2 ≤ c)
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i j : Fin k, (i : ℕ)+1 = (j : ℕ) → 8*c*w i ≤ w j)
    (i j : Fin k) (hij : i < j) : c*w i ≤ w j := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hm : Monotone w := Fin.monotone_iff_le_succ.mpr (by
      intro a
      have h := hs a.castSucc a.succ rfl
      have h0 := hw a.castSucc
      nlinarith [mul_nonneg (show 0 ≤ 8*c-1 by linarith) h0])
    let a : Fin k := ⟨i.val, by have hj := j.isLt; have hi : i.val < j.val := hij; omega⟩
    have heq : a.castSucc = i := by ext; rfl
    have hstep := hs a.castSucc a.succ rfl
    rw [heq] at hstep
    have hcw : c*w i ≤ w a.succ := by
      have hp : 0 ≤ c*w i := mul_nonneg (by linarith) (hw i)
      nlinarith
    apply hcw.trans
    apply hm
    change i.val + 1 ≤ j.val
    exact hij

theorem disjoint_bands (X : Data) (c : ℝ) (hc : 2 ≤ c)
    (hw : ∀ i, 0 ≤ X.w i)
    (hb : ∀ i : Fin X.K, X.band i = (range (⌊Real.exp (c*X.w i)⌋₊+1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hs : ∀ i j : Fin X.K, (i : ℕ)+1 = (j : ℕ) → 8*c*X.w i ≤ X.w j) :
    ∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j) := by
  have ordered : ∀ i j : Fin X.K, i < j → Disjoint (P X i) (P X j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro p hpi hpj
    have hi := (mem_filter.mp hpi).1
    have hj := (mem_filter.mp hpj).1
    rw [hb i, mem_filter, mem_range] at hi
    rw [hb j, mem_filter, mem_range] at hj
    have hpu : (p : ℝ) ≤ Real.exp (c*X.w i) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hi.1)).trans (Nat.floor_le (Real.exp_pos _).le)
    have hexp := Real.exp_le_exp.mpr (separation X.w c hc hw hs i j hij)
    linarith [hj.2.2]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered i j h
  · exact (ordered j i h).symm

theorem large_parameters (x F : ℝ) (hF : 1 ≤ F) (hx : Real.exp (Real.exp 1) ≤ x) :
    1 ≤ Real.log x ∧ Real.log 2 ≤ F * Real.log (Real.log x) := by
  have hL : Real.exp 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos (Real.exp 1)) hx
  have hLL : 1 ≤ Real.log (Real.log x) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hL
  have he : (1 : ℝ) ≤ Real.exp 1 := (Real.one_le_exp_iff.mpr (by norm_num))
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  refine ⟨he.trans hL, hlog2.trans ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hLL)]

theorem positive_affine (fa : ℕ) (ν : ℤ) (x : ℝ) (hfa : 1 ≤ fa)
    (hx : |(ν : ℝ)| +1 ≤ x) :
    ∀ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, 0 < (fa : ℤ)*(n : ℤ)+ν := by
  intro n hn
  have hnx : x < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp hn).1
  have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
  have hmul := mul_le_mul_of_nonneg_right hfaR (show (0 : ℝ) ≤ n by positivity)
  have h : (0 : ℝ) < (fa : ℝ)*n+ν := by nlinarith [neg_abs_le (ν : ℝ)]
  exact_mod_cast h

theorem normalized (C : ℕ) (hC : 1 ≤ C) (V : ℝ) (hV : 0 < V)
    (ξ γ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ (C : ℝ)) :
    (∀ p, ‖ξ p / (C : ℂ)‖ ≤ 1) ∧
    (∀ h, ‖gLow V γ h / (V : ℂ)‖ ≤ 1) := by
  have hCR : (0 : ℝ) < C := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hC)
  constructor
  · intro p
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hCR).mpr
    simpa using hξ p
  · intro h
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV]
    apply (div_le_iff₀ hV).mpr
    simp only [one_mul]
    unfold gLow
    split_ifs with hh
    · exact hh.2
    · simpa using hV.le

theorem combine (C k r : ℕ) (A L x K T G : ℝ) (hL : 0 < L)
    (hx : 0 ≤ x) (hG : 0 ≤ G) (S Slo Shi : ℂ)
    (heq : S = (C : ℂ)^k * ((L^(A+(r:ℝ)+1) : ℝ) : ℂ) * Slo + Shi)
    (hlo : ‖Slo‖ ≤ K*x*L^(-(A+(A+(r:ℝ)+1))))
    (hhi : ‖Shi‖ ≤ T*(G*L)*x*L^r / L^(A+(r:ℝ)+1)) :
    ‖S‖ ≤ ((C : ℝ)^k* |K| + |T| *G)*x*L^(-A) := by
  let M := A+(r:ℝ)+1
  have hV : 0 < L^M := Real.rpow_pos_of_pos hL _
  have hlo' : ‖Slo‖ ≤ |K| *x*L^(-(A+M)) := by
    apply hlo.trans
    dsimp [M]
    gcongr
    exact le_abs_self K
  have hhi' : ‖Shi‖ ≤ |T| *(G*L)*x*L^r / L^M := by
    apply hhi.trans
    dsimp [M]
    gcongr
    exact le_abs_self T
  have hlowpow : L^M * L^(-(A+M)) = L^(-A) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hhipow : L * L^r / L^M = L^(-A) := by
    calc L * L^r / L^M = L^(1:ℝ) * L^(r:ℝ) / L^M := by
          rw [Real.rpow_one, Real.rpow_natCast]
      _ = L^((1+(r:ℝ))-M) := by rw [Real.rpow_sub hL (1+(r:ℝ)) M, Real.rpow_add hL 1 (r:ℝ)]
      _ = _ := by congr 1; dsimp [M]; ring
  calc ‖S‖ ≤ ‖(C : ℂ)^k * ((L^M : ℝ) : ℂ) * Slo‖ + ‖Shi‖ := by
        rw [heq]; exact norm_add_le _ _
    _ = (C : ℝ)^k * L^M * ‖Slo‖ + ‖Shi‖ := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hV]
    _ ≤ (C : ℝ)^k * L^M * (|K| *x*L^(-(A+M))) +
          |T| *(G*L)*x*L^r / L^M := by
        exact add_le_add (mul_le_mul_of_nonneg_left hlo' (by positivity)) hhi'
    _ = (C : ℝ)^k * |K| * x * (L^M * L^(-(A+M))) +
          |T| *G*x*(L*L^r/L^M) := by ring
    _ = _ := by rw [hlowpow, hhipow]; ring

theorem model_weight (hCZ : CZLog) : ∃ G : ℝ, 0 ≤ G ∧
    ∀ x κ w : ℝ, Real.exp 1 ≤ x → 0 < κ → w ≤ Real.exp (Real.log x^(1-κ)) →
    ∀ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊,
      ‖(((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)‖ ≤ G*Real.log x := by
  obtain ⟨D, hD⟩ := hCZ
  refine ⟨2+ |D|, by positivity, ?_⟩
  intro x κ w hx hκ hw n hn
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hL : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hw' : w ≤ Real.exp (Real.log x) := by
    apply hw.trans
    apply Real.exp_le_exp.mpr
    calc Real.log x^(1-κ) ≤ Real.log x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ = Real.log x := Real.rpow_one _
  have hcz : Rough.cZ w ≤ |D| *Real.log x :=
    (hD _ _ hL hw').trans (mul_le_mul_of_nonneg_right (le_abs_self D) (by linarith))
  have hcz0 : 0 ≤ Rough.cZ w := by
    unfold Rough.cZ
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    apply div_nonneg (by linarith) (by linarith)
  have hr0 : 0 ≤ ArcsMS.RZ w n := by unfold ArcsMS.RZ; split_ifs <;> norm_num
  have hr1 : ArcsMS.RZ w n ≤ 1 := by unfold ArcsMS.RZ; split_ifs <;> norm_num
  have hlw0 : 0 ≤ Cof2.Lw w n := mul_nonneg hcz0 hr0
  have hlw : Cof2.Lw w n ≤ |D| *Real.log x := by
    apply le_trans (mul_le_mul_of_nonneg_left hr1 hcz0)
    simpa using hcz
  have hnlo : x < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp hn).1
  have hnhi : (n : ℝ) ≤ 2*x :=
    (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlambda : ArithmeticFunction.vonMangoldt n ≤ 2*Real.log x := by
    calc _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (2*x) := Real.log_le_log (hxpos.trans hnlo) hnhi
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hxpos.ne'
      _ ≤ _ := by linarith
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hlambda0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hDL : 0 ≤ |D| * Real.log x := mul_nonneg (abs_nonneg D) (by linarith)
  apply abs_le.mpr
  constructor <;> nlinarith

end TruncRootTools1220
