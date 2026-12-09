import DkPlan

/-!
# Proof of `DkPlan.Collect` (node n24 of DkModel, issue unit)

Fix `k ≥ 1` and real `C1, C2, C3, C6`; let `D` be the witness of `CZLog` and `D' = |D|`.
Take `x0 = e²`. For `x ≥ x0` and `2 ≤ w ≤ exp(L^{1/2})` write `L = log x ≥ 2`, `t = L^{1/2} = √L ≥ 1`
(`t² = L`), `z = log w` (`4/9 < log 2 ≤ z ≤ t`), `S = 1 + log(2x) = 1 + log 2 + L` (`1 ≤ S ≤ 3t²`),
`a = 1 − 1/(2k)`, `A = x L^{k−1} z^{k−1}/w`, `B = x exp(−L/(9kz))`, `E = exp(−t/(72k))`.
* `cZ w ≤ D' t`: `CZLog` at `L' = t ≥ 1`; the hypothesis `w ≤ exp t` is Collect's own.
* `x^a ≤ B exp(−L/(4k))` (from `z ≥ 4/9`), hence `x^a ≤ B`, and `t ≤ 1 + L/2 ≤ e^{L/2} ≤ x^a ≤ B`.
* `x (1+L)^{k−1} z^{k−1}/w ≤ 2^{k−1} A` (`1 + L ≤ 2L`).
* `exp(−L/(8kz)) = exp(−L/(9kz)) exp(−L/(72kz)) ≤ exp(−L/(9kz)) E` (`z ≤ t`, `L = t²`), and
 `exp(−L/(4kz)) ≤ exp(−L/(8kz))`, `exp(−L/(4k)) ≤ E`.
* Each of the three `cZ`-terms is at most `D' (t⁷ (3t²)^{k²} E) B ≤ D' J B`, where
 `J = 3^{k²} (2k²+7)! (72k)^{2k²+7}` (`u^n e^{−u/M} ≤ n! M^n`, from the exponential series).
Then `LHS ≤ α A + β B ≤ (α + β)(A + B)`, `α = |C6| 2^{k−1}`, `β = |C6|(1 + D') + (|C1|+|C2|+|C3|) D' J`.
-/

namespace Collect1361

open Finset

/-- `cZ w ≥ 0`. -/
theorem cZ_nonneg (w : ℝ) : 0 ≤ DkModel.cZ w := by
  unfold DkModel.cZ
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_nonneg <;> linarith

/-- `t^n e^{−t/M} ≤ n! M^n` for `t ≥ 0`, `M > 0` (exponential series). -/
theorem absorb (n : ℕ) (M t : ℝ) (hM : 0 < M) (ht : 0 ≤ t) :
    t ^ n * Real.exp (-(t / M)) ≤ (n.factorial : ℝ) * M ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (t / M) (div_nonneg ht hM.le) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h2 : (t / M) ^ n ≤ (n.factorial : ℝ) * Real.exp (t / M) := by
    rw [div_le_iff₀ hf] at h1
    linarith [mul_comm (Real.exp (t / M)) (n.factorial : ℝ)]
  have h3 : t ^ n = M ^ n * (t / M) ^ n := by
    rw [div_pow]
    field_simp
  have he : Real.exp (t / M) * Real.exp (-(t / M)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hMn : 0 ≤ M ^ n := pow_nonneg hM.le n
  have hE : 0 ≤ Real.exp (-(t / M)) := Real.exp_nonneg _
  calc t ^ n * Real.exp (-(t / M)) = M ^ n * (t / M) ^ n * Real.exp (-(t / M)) := by rw [h3]
    _ ≤ M ^ n * ((n.factorial : ℝ) * Real.exp (t / M)) * Real.exp (-(t / M)) := by
        apply mul_le_mul_of_nonneg_right _ hE
        exact mul_le_mul_of_nonneg_left h2 hMn
    _ = (n.factorial : ℝ) * M ^ n * (Real.exp (t / M) * Real.exp (-(t / M))) := by ring
    _ = (n.factorial : ℝ) * M ^ n := by rw [he, mul_one]

/-- The constant `J = 3^{k²} (2k²+7)! (72k)^{2k²+7}`. -/
noncomputable def J (k : ℕ) : ℝ :=
  3 ^ (k ^ 2) * ((2 * k ^ 2 + 7).factorial : ℝ) * (72 * (k : ℝ)) ^ (2 * k ^ 2 + 7)

theorem J_nonneg (k : ℕ) : 0 ≤ J k := by
  unfold J
  positivity

/-- `t⁷ (3t²)^{k²} exp(−t/(72k)) ≤ J` for `t ≥ 0`, `k ≥ 1`. -/
theorem unify (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 ≤ t) :
    t ^ 7 * (3 * t ^ 2) ^ (k ^ 2) * Real.exp (-(t / (72 * (k : ℝ)))) ≤ J k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hM : (0 : ℝ) < 72 * (k : ℝ) := by positivity
  have h1 : t ^ 7 * (3 * t ^ 2) ^ (k ^ 2) = 3 ^ (k ^ 2) * t ^ (2 * k ^ 2 + 7) := by ring
  have h2 := absorb (2 * k ^ 2 + 7) (72 * (k : ℝ)) t hM ht
  have h3 : (0:ℝ) ≤ 3 ^ (k ^ 2) := by positivity
  rw [h1]
  calc 3 ^ (k ^ 2) * t ^ (2 * k ^ 2 + 7) * Real.exp (-(t / (72 * (k : ℝ))))
      = 3 ^ (k ^ 2) * (t ^ (2 * k ^ 2 + 7) * Real.exp (-(t / (72 * (k : ℝ))))) := by ring
    _ ≤ 3 ^ (k ^ 2) * (((2 * k ^ 2 + 7).factorial : ℝ) * (72 * (k : ℝ)) ^ (2 * k ^ 2 + 7)) :=
        mul_le_mul_of_nonneg_left h2 h3
    _ = J k := by
        unfold J
        ring

/-- `C Y ≤ |C| U` for `0 ≤ Y ≤ U`. -/
theorem cmul_le {C Y U : ℝ} (hY : 0 ≤ Y) (hYU : Y ≤ U) : C * Y ≤ |C| * U :=
  le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) hY)
    (mul_le_mul_of_nonneg_left hYU (abs_nonneg C))

/-- `DkPlan.Collect`. -/
theorem collect : DkPlan.Collect := by
  intro hCZ k hk C1 C2 C3 C6
  obtain ⟨D, hD⟩ := hCZ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := hk0.ne'
  have hJ0 : 0 ≤ J k := J_nonneg k
  set D' : ℝ := |D| with hD'
  have hD'0 : 0 ≤ D' := abs_nonneg D
  set α : ℝ := |C6| * 2 ^ (k - 1) with hα
  set β : ℝ := |C6| * (1 + D') + (|C1| + |C2| + |C3|) * (D' * J k) with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  refine ⟨α + β, Real.exp 2, ?_⟩
  intro x w hx hw2 hwe
  -- facts about `x`, `w`, `log x`, `log w`, before abbreviating
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hL2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hx
    rwa [Real.log_exp] at this
  have hw0 : 0 < w := by linarith
  have hlog2 : (4 : ℝ) / 9 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hz_lo : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw2
  have hz_hi : Real.log w ≤ Real.log x ^ (1 / 2 : ℝ) := by
    have := Real.log_le_log hw0 hwe
    rwa [Real.log_exp] at this
  have ht_eq : Real.log x ^ (1 / 2 : ℝ) = Real.sqrt (Real.log x) := (Real.sqrt_eq_rpow _).symm
  have ht1 : 1 ≤ Real.log x ^ (1 / 2 : ℝ) := by
    rw [ht_eq]
    exact Real.one_le_sqrt.mpr (by linarith)
  have htsq : (Real.log x ^ (1 / 2 : ℝ)) ^ 2 = Real.log x := by
    rw [ht_eq]
    exact Real.sq_sqrt (by linarith)
  have hcz : DkModel.cZ w ≤ D' * Real.log x ^ (1 / 2 : ℝ) :=
    le_trans (hD _ w ht1 hwe) (mul_le_mul_of_nonneg_right (le_abs_self D) (by linarith))
  have hcz0 : 0 ≤ DkModel.cZ w := cZ_nonneg w
  have hS_eq : 1 + Real.log (2 * x) = 1 + Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    ring
  have hxa : x ^ (1 - 1 / (2 * (k : ℝ))) = Real.exp (Real.log x * (1 - 1 / (2 * (k : ℝ)))) :=
    Real.rpow_def_of_pos hx0 _
  have hxexp : x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
  have hS1 : 1 ≤ 1 + Real.log (2 * x) := by
    rw [hS_eq]
    linarith
  have hS_rpow : (1 + Real.log (2 * x)) ^ (((k : ℝ) ^ 2 - 1) / 2) ≤
      (1 + Real.log (2 * x)) ^ (k ^ 2) := by
    have hexp : ((k : ℝ) ^ 2 - 1) / 2 ≤ ((k ^ 2 : ℕ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
      linarith
    have := Real.rpow_le_rpow_of_exponent_le hS1 hexp
    rwa [Real.rpow_natCast] at this
  have hz_rpow : Real.log w ^ ((7 : ℝ) / 2) ≤ (Real.log x ^ (1 / 2 : ℝ)) ^ 6 := by
    calc Real.log w ^ ((7 : ℝ) / 2) ≤ (Real.log x ^ (1 / 2 : ℝ)) ^ ((7 : ℝ) / 2) :=
          Real.rpow_le_rpow (by linarith) hz_hi (by norm_num)
      _ ≤ (Real.log x ^ (1 / 2 : ℝ)) ^ ((6 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      _ = (Real.log x ^ (1 / 2 : ℝ)) ^ 6 := Real.rpow_natCast _ 6
  have hS_rpow0 : 0 ≤ (1 + Real.log (2 * x)) ^ (((k : ℝ) ^ 2 - 1) / 2) :=
    Real.rpow_nonneg (by linarith) _
  have hz_rpow0 : 0 ≤ Real.log w ^ ((7 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hxa0 : 0 ≤ x ^ (1 - 1 / (2 * (k : ℝ))) := Real.rpow_nonneg hx0.le _
  -- abbreviations
  set L := Real.log x with hL
  set t := L ^ (1 / 2 : ℝ) with ht
  set z := Real.log w with hz
  set S := 1 + Real.log (2 * x) with hS
  set c := DkModel.cZ w with hc
  set a := 1 - 1 / (2 * (k : ℝ)) with ha
  set E := Real.exp (-(t / (72 * (k : ℝ)))) with hE
  set B := x * Real.exp (-L / (9 * (k : ℝ) * z)) with hB
  set A := x * L ^ (k - 1) * z ^ (k - 1) / w with hA
  have hL0 : 0 ≤ L := by linarith
  have ht0 : 0 ≤ t := by linarith
  have htL : t ≤ L := by
    calc t ≤ t ^ 2 := le_self_pow₀ ht1 (by norm_num)
      _ = L := htsq
  have hz0 : 0 < z := by linarith
  have hzne : z ≠ 0 := hz0.ne'
  have hS3 : S ≤ 3 * t ^ 2 := by
    rw [hS_eq, htsq]
    linarith
  have hS0 : 0 ≤ S := by linarith
  have hSk : S ^ (k ^ 2) ≤ (3 * t ^ 2) ^ (k ^ 2) := pow_le_pow_left₀ hS0 hS3 _
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hB0 : 0 ≤ B := mul_nonneg hx0.le (Real.exp_nonneg _)
  have hA0 : 0 ≤ A :=
    div_nonneg (mul_nonneg (mul_nonneg hx0.le (pow_nonneg hL0 _)) (pow_nonneg hz0.le _)) hw0.le
  have hkk : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  -- `x^a ≤ B exp(−L/(4k))`
  have hxaB : x ^ a ≤ B * Real.exp (-(L / (4 * (k : ℝ)))) := by
    have h49 : (4 : ℝ) ≤ 9 * z := by linarith
    have h1 : L / (9 * (k : ℝ) * z) ≤ L / (4 * k) := by
      apply div_le_div_of_nonneg_left hL0 (by positivity)
      have := mul_le_mul_of_nonneg_left h49 hk0.le
      linarith
    have h3 : L * (1 - 1 / (2 * (k : ℝ))) = L - L / (4 * k) - L / (4 * k) := by
      field_simp
      ring
    have hR : B * Real.exp (-(L / (4 * (k : ℝ)))) =
        Real.exp (L + -L / (9 * (k : ℝ) * z) + -(L / (4 * k))) := by
      rw [hB]
      conv_lhs => rw [hxexp]
      rw [← Real.exp_add, ← Real.exp_add]
    rw [hxa, hR, ha, h3, neg_div]
    apply Real.exp_le_exp.mpr
    linarith
  have hexp4 : Real.exp (-(L / (4 * (k : ℝ)))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ L / (4 * (k : ℝ)) := div_nonneg hL0 (by positivity)
    linarith
  have hxaB' : x ^ a ≤ B := le_trans hxaB (mul_le_of_le_one_right hB0 hexp4)
  -- `t ≤ B`
  have htB : t ≤ B := by
    have h1 : t ≤ 1 + L / 2 := by
      have := sq_nonneg (t - 1)
      rw [← htsq]
      linarith
    have h2 : 1 + L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
    have h3 : Real.exp (L / 2) ≤ x ^ a := by
      rw [hxa]
      apply Real.exp_le_exp.mpr
      have h4 : 1 / (2 * (k : ℝ)) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      rw [ha]
      have := mul_le_mul_of_nonneg_left h4 hL0
      linarith
    linarith
  -- the first error term of `EvalI`
  have hF6a : x * (1 + L) ^ (k - 1) * z ^ (k - 1) / w ≤ 2 ^ (k - 1) * A := by
    have h1 : (1 + L) ^ (k - 1) ≤ 2 ^ (k - 1) * L ^ (k - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    have h2 : 0 ≤ x * z ^ (k - 1) / w := div_nonneg (mul_nonneg hx0.le (pow_nonneg hz0.le _)) hw0.le
    calc x * (1 + L) ^ (k - 1) * z ^ (k - 1) / w = (1 + L) ^ (k - 1) * (x * z ^ (k - 1) / w) := by
          ring
      _ ≤ (2 ^ (k - 1) * L ^ (k - 1)) * (x * z ^ (k - 1) / w) := mul_le_mul_of_nonneg_right h1 h2
      _ = 2 ^ (k - 1) * A := by
          rw [hA]
          ring
  have hF6 : x * (1 + L) ^ (k - 1) * z ^ (k - 1) / w + x ^ a + c ≤ 2 ^ (k - 1) * A + (1 + D') * B := by
    have h1 : c ≤ D' * B := le_trans hcz (mul_le_mul_of_nonneg_left htB hD'0)
    linarith
  have hF60 : 0 ≤ x * (1 + L) ^ (k - 1) * z ^ (k - 1) / w + x ^ a + c := by
    have : 0 ≤ x * (1 + L) ^ (k - 1) * z ^ (k - 1) / w :=
      div_nonneg (mul_nonneg (mul_nonneg hx0.le (pow_nonneg (by linarith) _)) (pow_nonneg hz0.le _))
        hw0.le
    linarith
  -- exponential comparisons
  have hexp8 : Real.exp (-L / (8 * (k : ℝ) * z)) =
      Real.exp (-L / (9 * (k : ℝ) * z)) * Real.exp (-(L / (72 * (k : ℝ) * z))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hexp72 : Real.exp (-(L / (72 * (k : ℝ) * z))) ≤ E := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ 72 * (k : ℝ) * t * (t - z) :=
      mul_nonneg (mul_nonneg (by positivity) ht0) (sub_nonneg.mpr hz_hi)
    rw [← htsq]
    linarith
  have hexp44 : Real.exp (-(L / (4 * (k : ℝ)))) ≤ E := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : t * (4 * (k : ℝ)) ≤ L * (4 * (k : ℝ)) := mul_le_mul_of_nonneg_right htL (by positivity)
    have h2 : 0 ≤ L * (k : ℝ) := mul_nonneg hL0 hk0.le
    linarith
  have hexp48 : Real.exp (-L / (4 * (k : ℝ) * z)) ≤ Real.exp (-L / (8 * (k : ℝ) * z)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    apply neg_le_neg
    have : 0 ≤ (k : ℝ) * z := mul_nonneg hk0.le hz0.le
    exact div_le_div_of_nonneg_left hL0 (by positivity) (by linarith)
  have hexp8' : Real.exp (-L / (8 * (k : ℝ) * z)) ≤ Real.exp (-L / (9 * (k : ℝ) * z)) * E := by
    rw [hexp8]
    exact mul_le_mul_of_nonneg_left hexp72 (Real.exp_nonneg _)
  -- the common bound
  have hPE : t ^ 7 * (3 * t ^ 2) ^ (k ^ 2) * E ≤ J k := unify k hk t ht0
  have hP0 : 0 ≤ (3 * t ^ 2) ^ (k ^ 2) := pow_nonneg (by positivity) _
  have hct : c ≤ D' * t := hcz
  have hct7 : c ≤ D' * t ^ 7 :=
    le_trans hcz (mul_le_mul_of_nonneg_left (le_self_pow₀ ht1 (by norm_num)) hD'0)
  -- `NonPrinc` term
  have hY2 : c * (x ^ a * S ^ (k - 1)) ≤ D' * J k * B := by
    have h2 : x ^ a ≤ B * E := le_trans hxaB (mul_le_mul_of_nonneg_left hexp44 hB0)
    have h3 : S ^ (k - 1) ≤ (3 * t ^ 2) ^ (k ^ 2) :=
      le_trans (pow_le_pow_right₀ hS1 (le_trans (Nat.sub_le k 1) hkk)) hSk
    calc c * (x ^ a * S ^ (k - 1)) ≤ (D' * t ^ 7) * ((B * E) * (3 * t ^ 2) ^ (k ^ 2)) := by
          apply mul_le_mul hct7 (mul_le_mul h2 h3 (pow_nonneg hS0 _) (mul_nonneg hB0 hE0))
            (mul_nonneg hxa0 (pow_nonneg hS0 _)) (mul_nonneg hD'0 (pow_nonneg ht0 _))
      _ = D' * (t ^ 7 * (3 * t ^ 2) ^ (k ^ 2) * E) * B := by ring
      _ ≤ D' * J k * B := by
          apply mul_le_mul_of_nonneg_right _ hB0
          exact mul_le_mul_of_nonneg_left hPE hD'0
  have hY20 : 0 ≤ c * (x ^ a * S ^ (k - 1)) := mul_nonneg hcz0 (mul_nonneg hxa0 (pow_nonneg hS0 _))
  -- `Large` term
  have hY1 : c * (x * S ^ (((k : ℝ) ^ 2 - 1) / 2) * z ^ ((7 : ℝ) / 2) *
      Real.exp (-L / (8 * (k : ℝ) * z))) ≤ D' * J k * B := by
    have h3 : S ^ (((k : ℝ) ^ 2 - 1) / 2) ≤ (3 * t ^ 2) ^ (k ^ 2) := le_trans hS_rpow hSk
    calc c * (x * S ^ (((k : ℝ) ^ 2 - 1) / 2) * z ^ ((7 : ℝ) / 2) * Real.exp (-L / (8 * (k : ℝ) * z)))
        ≤ (D' * t) * (x * (3 * t ^ 2) ^ (k ^ 2) * t ^ 6 *
            (Real.exp (-L / (9 * (k : ℝ) * z)) * E)) := by
          apply mul_le_mul hct _ (by positivity) (mul_nonneg hD'0 ht0)
          apply mul_le_mul _ hexp8' (Real.exp_nonneg _) (by positivity)
          apply mul_le_mul _ hz_rpow hz_rpow0 (by positivity)
          exact mul_le_mul_of_nonneg_left h3 hx0.le
      _ = D' * (t ^ 7 * (3 * t ^ 2) ^ (k ^ 2) * E) * B := by
          rw [hB]
          ring
      _ ≤ D' * J k * B := by
          apply mul_le_mul_of_nonneg_right _ hB0
          exact mul_le_mul_of_nonneg_left hPE hD'0
  have hY10 : 0 ≤ c * (x * S ^ (((k : ℝ) ^ 2 - 1) / 2) * z ^ ((7 : ℝ) / 2) *
      Real.exp (-L / (8 * (k : ℝ) * z))) :=
    mul_nonneg hcz0 (mul_nonneg (mul_nonneg (mul_nonneg hx0.le hS_rpow0) hz_rpow0) (Real.exp_nonneg _))
  -- `Tail` term
  have hY3 : c * (x * S ^ (k ^ 2 - 1) * z ^ 6 * Real.exp (-L / (4 * (k : ℝ) * z))) ≤ D' * J k * B := by
    have h3 : S ^ (k ^ 2 - 1) ≤ (3 * t ^ 2) ^ (k ^ 2) :=
      le_trans (pow_le_pow_right₀ hS1 (Nat.sub_le _ 1)) hSk
    have h4 : z ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ hz0.le hz_hi 6
    have h5 : Real.exp (-L / (4 * (k : ℝ) * z)) ≤ Real.exp (-L / (9 * (k : ℝ) * z)) * E :=
      le_trans hexp48 hexp8'
    calc c * (x * S ^ (k ^ 2 - 1) * z ^ 6 * Real.exp (-L / (4 * (k : ℝ) * z)))
        ≤ (D' * t) * (x * (3 * t ^ 2) ^ (k ^ 2) * t ^ 6 *
            (Real.exp (-L / (9 * (k : ℝ) * z)) * E)) := by
          apply mul_le_mul hct _ (by positivity) (mul_nonneg hD'0 ht0)
          apply mul_le_mul _ h5 (Real.exp_nonneg _) (by positivity)
          apply mul_le_mul _ h4 (pow_nonneg hz0.le _) (by positivity)
          exact mul_le_mul_of_nonneg_left h3 hx0.le
      _ = D' * (t ^ 7 * (3 * t ^ 2) ^ (k ^ 2) * E) * B := by
          rw [hB]
          ring
      _ ≤ D' * J k * B := by
          apply mul_le_mul_of_nonneg_right _ hB0
          exact mul_le_mul_of_nonneg_left hPE hD'0
  have hY30 : 0 ≤ c * (x * S ^ (k ^ 2 - 1) * z ^ 6 * Real.exp (-L / (4 * (k : ℝ) * z))) :=
    mul_nonneg hcz0 (mul_nonneg (mul_nonneg (mul_nonneg hx0.le (pow_nonneg hS0 _))
      (pow_nonneg hz0.le _)) (Real.exp_nonneg _))
  -- assembly
  calc _ = C6 * (x * (1 + L) ^ (k - 1) * z ^ (k - 1) / w + x ^ a + c) +
        C2 * (c * (x ^ a * S ^ (k - 1))) +
        C1 * (c * (x * S ^ (((k : ℝ) ^ 2 - 1) / 2) * z ^ ((7 : ℝ) / 2) *
          Real.exp (-L / (8 * (k : ℝ) * z)))) +
        C3 * (c * (x * S ^ (k ^ 2 - 1) * z ^ 6 * Real.exp (-L / (4 * (k : ℝ) * z)))) := by ring
    _ ≤ |C6| * (2 ^ (k - 1) * A + (1 + D') * B) + |C2| * (D' * J k * B) +
        |C1| * (D' * J k * B) + |C3| * (D' * J k * B) :=
        add_le_add (add_le_add (add_le_add (cmul_le hF60 hF6) (cmul_le hY20 hY2))
          (cmul_le hY10 hY1)) (cmul_le hY30 hY3)
    _ = α * A + β * B := by
        rw [hα, hβ]
        ring
    _ ≤ (α + β) * (A + B) := by
        have e : (α + β) * (A + B) = α * A + β * B + (α * B + β * A) := by ring
        rw [e]
        linarith [mul_nonneg hα0 hB0, mul_nonneg hβ0 hA0]

end Collect1361
