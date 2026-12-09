import TitchPlan

/-!
# `TitchPlan.MellinBound`

Route (n40, sec. 3-4). For real `σ ∈ (1, 2]`:
* `LSeries (dk k) σ = ζ(σ)^k` (`ArithmeticFunction.LSeriesHasSum_zeta`, `ArithmeticFunction.LSeriesHasSum_mul`);
* `LSeries (dk k) σ = σ ∫_{t > 1} D_k(t) t^{-(σ+1)} dt` (`LSeries_eq_mul_integral'`, with `r = (1+σ)/2`; the growth
 hypothesis `D_k(n) = O(n^r)` comes from `PolyApprox` itself);
* `∫_{t > 1} t^{-σ} (log t)^j dt = j!/(σ-1)^{j+1}` (`moment`, substitution `t = e^u` and the Gamma integral);
* the error `E(t) = D_k(t) - t P(log t)` gives `|E(t) t^{-(σ+1)}| ≤ K L t^{-1-1/(2k)}`, integrable and free of `σ`.
-/

namespace TitchMellin1327

open Finset Titch Filter Topology MeasureTheory Asymptotics

/-- The cast of `ζ^m` to `ℂ`-valued arithmetic functions is the `m`-th power of the cast of `ζ`. -/
lemma natCoe_zeta_pow (m : ℕ) :
    (((ArithmeticFunction.zeta ^ m : ArithmeticFunction ℕ)) : ArithmeticFunction ℂ) =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) ^ m := by
  induction m with
  | zero => simp [ArithmeticFunction.natCoe_one]
  | succ m ih => rw [pow_succ, ArithmeticFunction.natCoe_mul, ih, pow_succ]

/-- `∑ d_k(n) n^{-s} = ζ(s)^k` for `Re s > 1`, `k ≥ 1`. -/
lemma lseries_dk (k : ℕ) (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (dk k) s (riemannZeta s ^ k) := by
  set Z : ArithmeticFunction ℂ :=
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) with hZdef
  have hZ : LSeriesHasSum (fun n => Z n) s (riemannZeta s) := by
    have := ArithmeticFunction.LSeriesHasSum_zeta hs
    convert this using 1
    funext n
    rw [hZdef, ArithmeticFunction.natCoe_apply]
  have hpow : ∀ m : ℕ, LSeriesHasSum (fun n => (Z ^ (m + 1)) n) s (riemannZeta s ^ (m + 1)) := by
    intro m
    induction m with
    | zero => simpa using hZ
    | succ m ih =>
      rw [pow_succ Z (m + 1), pow_succ (riemannZeta s) (m + 1)]
      exact ArithmeticFunction.LSeriesHasSum_mul ih hZ
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  convert hpow m using 1
  funext n
  simp only [dk, hZdef]
  rw [← natCoe_zeta_pow, ArithmeticFunction.natCoe_apply]

/-- `(1 + log t)^k ≤ (1 + 1/ε)^k t^{kε}` for `t ≥ 1`, `ε > 0`. -/
lemma logpow_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 1 ≤ t) :
    (1 + Real.log t) ^ k ≤ (1 + 1 / ε) ^ k * t ^ ((k : ℝ) * ε) := by
  have h1 : Real.log t ≤ t ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have h2 : 1 ≤ t ^ ε := Real.one_le_rpow ht hε.le
  have h3 : 1 + Real.log t ≤ (1 + 1 / ε) * t ^ ε := by
    have e : t ^ ε / ε = (1 / ε) * t ^ ε := by ring
    have : 0 ≤ 1 / ε := by positivity
    nlinarith
  have h4 : 0 ≤ 1 + Real.log t := by have := Real.log_nonneg ht; linarith
  calc (1 + Real.log t) ^ k ≤ ((1 + 1 / ε) * t ^ ε) ^ k := pow_le_pow_left₀ h4 h3 k
    _ = (1 + 1 / ε) ^ k * t ^ ((k : ℝ) * ε) := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ ε) k, ← Real.rpow_mul (by linarith), mul_comm ε]

/-- `∫_{t > 1} t^{-1-a} (log t)^j dt = j!/a^{j+1}` for `a > 0`, with integrability. -/
lemma moment (j : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (-1 - a) * Real.log t ^ j) (Set.Ioi 1) ∧
      ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - a) * Real.log t ^ j = (j.factorial : ℝ) / a ^ (j + 1) := by
  have himg : Real.exp '' Set.Ioi 0 = Set.Ioi 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Real.one_lt_exp_iff.mpr hx
    · intro hy
      have hy' : (1 : ℝ) < y := hy
      exact ⟨Real.log y, Real.log_pos hy', Real.exp_log (by linarith)⟩
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt Real.exp (Real.exp x) (Set.Ioi 0) x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hinj : Set.InjOn Real.exp (Set.Ioi 0) := Real.exp_injective.injOn
  have hcomp : Set.EqOn
      (fun x : ℝ => |Real.exp x| • ((Real.exp x) ^ (-1 - a) * Real.log (Real.exp x) ^ j))
      (fun x : ℝ => x ^ (j : ℝ) * Real.exp (-a * x ^ (1 : ℝ))) (Set.Ioi 0) := by
    intro x _
    simp only [smul_eq_mul, abs_of_pos (Real.exp_pos x), Real.log_exp, Real.rpow_one,
      Real.rpow_natCast]
    rw [← Real.exp_mul]
    have : Real.exp x * Real.exp (x * (-1 - a)) = Real.exp (-a * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp x * (Real.exp (x * (-1 - a)) * x ^ j)
        = (Real.exp x * Real.exp (x * (-1 - a))) * x ^ j := by ring
      _ = x ^ j * Real.exp (-a * x) := by rw [this]; ring
  have hGint : IntegrableOn (fun x : ℝ => x ^ (j : ℝ) * Real.exp (-a * x ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)
      one_pos ha
  constructor
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj]
    exact hGint.congr_fun hcomp.symm measurableSet_Ioi
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj,
      setIntegral_congr_fun measurableSet_Ioi hcomp]
    have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ) + 1) (r := a) (by positivity) ha
    have hcongr : Set.EqOn (fun x : ℝ => x ^ (j : ℝ) * Real.exp (-a * x ^ (1 : ℝ)))
        (fun x : ℝ => x ^ ((j : ℝ) + 1 - 1) * Real.exp (-(a * x))) (Set.Ioi 0) := by
      intro x _
      simp only [Real.rpow_one, add_sub_cancel_right, neg_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hG]
    have hj1 : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [Real.Gamma_nat_eq_factorial, hj1, Real.rpow_natCast, one_div_pow]
    field_simp

/-- `TitchPlan.MellinBound`. -/
theorem mellinBound : TitchPlan.MellinBound := by
  intro k c K hk hP
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  -- `K ≥ 0`, from `PolyApprox` at `Y = 1`
  have hK : 0 ≤ K := by
    have h1 := hP 1 le_rfl
    simp only [Real.log_one, add_zero, one_pow, mul_one, Real.one_rpow] at h1
    exact le_trans (norm_nonneg _) h1
  -- the `σ`-free dominating function `H t = K L t^e`, `e = -1 - 1/(2k)`
  set ε : ℝ := 1 / (2 * (k : ℝ) ^ 2) with hε
  have hεpos : 0 < ε := by positivity
  set L : ℝ := (1 + 1 / ε) ^ k with hL
  have hLpos : 0 ≤ L := by positivity
  set e : ℝ := -1 - 1 / (2 * (k : ℝ)) with he
  have he1 : e < -1 := by
    have : 0 < 1 / (2 * (k : ℝ)) := by positivity
    linarith
  have hkε : (k : ℝ) * ε = 1 / (2 * (k : ℝ)) := by
    rw [hε]; field_simp
  set H : ℝ → ℝ := fun t => K * L * t ^ e with hH
  have hHint : IntegrableOn H (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt he1 one_pos).const_mul (K * L)
  refine ⟨∫ t in Set.Ioi (1 : ℝ), H t, fun σ hσ1 hσ2 => ?_⟩
  -- notation
  set D : ℝ → ℂ := fun t => ∑ n ∈ Icc 1 ⌊t⌋₊, dk k n with hD
  set P : ℝ → ℂ := fun t => ∑ j ∈ range (k + 1), c j * ((Real.log t : ℝ) : ℂ) ^ j with hPd
  set w : ℝ → ℂ := fun t => (t : ℂ) ^ (-((σ : ℂ) + 1)) with hw
  set E : ℝ → ℂ := fun t => D t - (t : ℂ) * P t with hE
  -- 1. the L-series of `d_k` at `σ`
  have hLs : LSeries (dk k) σ = riemannZeta σ ^ k :=
    (lseries_dk k hk (by simpa using hσ1)).LSeries_eq
  -- 2. the growth hypothesis of `LSeries_eq_mul_integral'`, with `r = (1+σ)/2`
  have hO : (fun n : ℕ => ∑ m ∈ Icc 1 n, ‖dk k m‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 + σ) / 2) := by
    set ε' : ℝ := (σ - 1) / (2 * (k : ℝ)) with hε'
    have hε'pos : 0 < ε' := by
      apply div_pos
      · linarith
      · positivity
    have hkε' : (k : ℝ) * ε' = (σ - 1) / 2 := by
      rw [hε']; field_simp
    set Cc : ℝ := ∑ j ∈ range (k + 1), ‖c j‖ with hCc
    have hCc0 : 0 ≤ Cc := Finset.sum_nonneg (fun j _ => norm_nonneg _)
    refine IsBigO.of_bound ((K + Cc) * (1 + 1 / ε') ^ k) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn'
    have hnorm : ∑ m ∈ Icc 1 n, ‖dk k m‖ = ‖∑ m ∈ Icc 1 n, dk k m‖ := by
      have h1 : ∑ m ∈ Icc 1 n, dk k m =
          (((∑ m ∈ Icc 1 n, (ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) m : ℕ)) : ℂ) := by
        simp only [dk, Nat.cast_sum]
      rw [h1, Complex.norm_natCast]
      simp only [dk, Complex.norm_natCast, Nat.cast_sum]
    have hsum0 : 0 ≤ ∑ m ∈ Icc 1 n, ‖dk k m‖ := Finset.sum_nonneg (fun m _ => norm_nonneg _)
    rw [Real.norm_of_nonneg hsum0, hnorm, Real.norm_of_nonneg (by positivity)]
    have hPn := hP n hn'
    rw [Nat.floor_natCast, Complex.ofReal_natCast] at hPn
    -- `‖n P(log n)‖ ≤ Cc n (1 + log n)^k`
    have hPb : ‖(n : ℂ) * ∑ j ∈ range (k + 1), c j * ((Real.log n : ℝ) : ℂ) ^ j‖ ≤
        (n : ℝ) * (Cc * (1 + Real.log n) ^ k) := by
      rw [norm_mul, Complex.norm_natCast]
      gcongr
      calc ‖∑ j ∈ range (k + 1), c j * ((Real.log n : ℝ) : ℂ) ^ j‖
          ≤ ∑ j ∈ range (k + 1), ‖c j * ((Real.log n : ℝ) : ℂ) ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ range (k + 1), ‖c j‖ * (1 + Real.log n) ^ k := by
            apply Finset.sum_le_sum
            intro j hj
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog0]
            gcongr
            calc Real.log n ^ j ≤ (1 + Real.log n) ^ j := by gcongr; linarith
              _ ≤ (1 + Real.log n) ^ k := pow_le_pow_right₀ (by linarith) hjk
        _ = Cc * (1 + Real.log n) ^ k := by rw [hCc, Finset.sum_mul]
    -- `‖E(n)‖ ≤ K n (1 + log n)^k`
    have hEb : K * (n : ℝ) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log n) ^ k ≤
        K * (n : ℝ) * (1 + Real.log n) ^ k := by
      have : (n : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le hn'
              have : 0 ≤ 1 / (k : ℝ) := by positivity
              linarith
          _ = n := Real.rpow_one _
      gcongr
    have hlp := logpow_le k hε'pos hn'
    rw [hkε'] at hlp
    calc ‖∑ m ∈ Icc 1 n, dk k m‖
        = ‖(∑ m ∈ Icc 1 n, dk k m - (n : ℂ) * ∑ j ∈ range (k + 1), c j * ((Real.log n : ℝ) : ℂ) ^ j) +
            (n : ℂ) * ∑ j ∈ range (k + 1), c j * ((Real.log n : ℝ) : ℂ) ^ j‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖∑ m ∈ Icc 1 n, dk k m - (n : ℂ) * ∑ j ∈ range (k + 1), c j * ((Real.log n : ℝ) : ℂ) ^ j‖ +
            ‖(n : ℂ) * ∑ j ∈ range (k + 1), c j * ((Real.log n : ℝ) : ℂ) ^ j‖ := norm_add_le _ _
      _ ≤ K * (n : ℝ) * (1 + Real.log n) ^ k + (n : ℝ) * (Cc * (1 + Real.log n) ^ k) := by
          exact add_le_add (hPn.trans hEb) hPb
      _ = (K + Cc) * (n : ℝ) * (1 + Real.log n) ^ k := by ring
      _ ≤ (K + Cc) * (n : ℝ) * ((1 + 1 / ε') ^ k * (n : ℝ) ^ ((σ - 1) / 2)) := by
          gcongr
      _ = (K + Cc) * (1 + 1 / ε') ^ k * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((σ - 1) / 2)) := by
          rw [Real.rpow_one]; ring
      _ = (K + Cc) * (1 + 1 / ε') ^ k * (n : ℝ) ^ ((1 + σ) / 2) := by
          rw [← Real.rpow_add (by linarith)]
          congr 2
          ring
  -- 3. the integral identity of `SumCoeff`
  have hI : LSeries (dk k) σ = σ * ∫ t in Set.Ioi (1 : ℝ), D t * w t :=
    LSeries_eq_mul_integral' (dk k) (r := (1 + σ) / 2) (by linarith) (s := (σ : ℂ))
      (by simp only [Complex.ofReal_re]; linarith) hO
  -- 4. the pointwise bound of the error, uniform in `σ`
  have hbound : ∀ t ∈ Set.Ioi (1 : ℝ), ‖E t * w t‖ ≤ H t := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have ht0 : (0 : ℝ) < t := by linarith
    have h1 : ‖E t‖ ≤ K * t ^ (1 - 1 / (k : ℝ)) * (1 + Real.log t) ^ k := hP t ht1
    have h2 := logpow_le k hεpos ht1
    rw [hkε] at h2
    have h3 : ‖w t‖ = t ^ (-(σ + 1)) := by
      rw [hw, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp
    calc ‖E t * w t‖ = ‖E t‖ * t ^ (-(σ + 1)) := by rw [norm_mul, h3]
      _ ≤ (K * t ^ (1 - 1 / (k : ℝ)) * (L * t ^ (1 / (2 * (k : ℝ))))) * t ^ (-(σ + 1)) := by
          gcongr
          calc ‖E t‖ ≤ K * t ^ (1 - 1 / (k : ℝ)) * (1 + Real.log t) ^ k := h1
            _ ≤ K * t ^ (1 - 1 / (k : ℝ)) * (L * t ^ (1 / (2 * (k : ℝ)))) := by gcongr
      _ = K * L * t ^ ((1 - 1 / (k : ℝ)) + 1 / (2 * (k : ℝ)) + -(σ + 1)) := by
          rw [Real.rpow_add ht0, Real.rpow_add ht0]; ring
      _ ≤ K * L * t ^ e := by
          have hexp : 1 - 1 / (k : ℝ) + 1 / (2 * (k : ℝ)) + -(σ + 1) ≤ e := by
            rw [he]
            have : 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by field_simp; ring
            linarith
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp)
            (mul_nonneg hK hLpos)
  -- 5. integrability of the error and of the polynomial part
  have hmeasD : Measurable D := by
    have : D = (fun m : ℕ => ∑ n ∈ Icc 1 m, dk k n) ∘ (fun t : ℝ => ⌊t⌋₊) := rfl
    rw [this]
    exact measurable_from_nat.comp Nat.measurable_floor
  have hmeasP : Measurable P := by
    rw [hPd]
    refine Finset.measurable_sum _ (fun j _ => ?_)
    exact measurable_const.mul ((Complex.measurable_ofReal.comp Real.measurable_log).pow_const j)
  have hmeasw : Measurable w := Complex.measurable_ofReal.pow_const _
  have hmeasEw : Measurable (fun t => E t * w t) :=
    (hmeasD.sub (Complex.measurable_ofReal.mul hmeasP)).mul hmeasw
  have hEint : IntegrableOn (fun t => E t * w t) (Set.Ioi 1) := by
    refine Integrable.mono' hHint hmeasEw.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall hbound
  have hmom : ∀ j : ℕ, IntegrableOn (fun t : ℝ => t ^ (-1 - (σ - 1)) * Real.log t ^ j) (Set.Ioi 1) ∧
      ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - (σ - 1)) * Real.log t ^ j =
        (j.factorial : ℝ) / (σ - 1) ^ (j + 1) := fun j => moment j (by linarith)
  have hfi : ∀ j ∈ range (k + 1), Integrable
      (fun t : ℝ => c j * (((t ^ (-1 - (σ - 1)) * Real.log t ^ j : ℝ)) : ℂ))
      (volume.restrict (Set.Ioi 1)) := by
    intro j _
    have h := (hmom j).1.ofReal (𝕜 := ℂ)
    exact h.const_mul (c j)
  have hpolyint : IntegrableOn (fun t : ℝ => ∑ j ∈ range (k + 1),
      c j * (((t ^ (-1 - (σ - 1)) * Real.log t ^ j : ℝ)) : ℂ)) (Set.Ioi 1) :=
    integrable_finsetSum _ hfi
  -- 6. split the integral
  have hpt : Set.EqOn (fun t => D t * w t) (fun t => E t * w t + ∑ j ∈ range (k + 1),
      c j * (((t ^ (-1 - (σ - 1)) * Real.log t ^ j : ℝ)) : ℂ)) (Set.Ioi 1) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by have : (1 : ℝ) < t := ht; linarith
    have hwt : (t : ℂ) * w t = ((t ^ (-1 - (σ - 1)) : ℝ) : ℂ) := by
      have hr : t * t ^ (-(σ + 1)) = t ^ (-1 - (σ - 1)) := by
        calc t * t ^ (-(σ + 1)) = t ^ (1 : ℝ) * t ^ (-(σ + 1)) := by rw [Real.rpow_one]
          _ = t ^ ((1 : ℝ) + -(σ + 1)) := by rw [Real.rpow_add ht0]
          _ = t ^ (-1 - (σ - 1)) := by congr 1; ring
      rw [← hr, hw]
      push_cast
      rw [Complex.ofReal_cpow ht0.le]
      push_cast
      ring_nf
    have hPw : (t : ℂ) * P t * w t = ∑ j ∈ range (k + 1),
        c j * (((t ^ (-1 - (σ - 1)) * Real.log t ^ j : ℝ)) : ℂ) := by
      rw [mul_comm (t : ℂ) (P t), mul_assoc, hwt]
      have hP' : P t = ∑ j ∈ range (k + 1), c j * ((Real.log t : ℝ) : ℂ) ^ j := rfl
      rw [hP', Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      push_cast
      ring
    have hE' : E t = D t - (t : ℂ) * P t := rfl
    show D t * w t = E t * w t + ∑ j ∈ range (k + 1),
      c j * (((t ^ (-1 - (σ - 1)) * Real.log t ^ j : ℝ)) : ℂ)
    rw [hE', sub_mul, hPw]
    ring
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), D t * w t = (∫ t in Set.Ioi (1 : ℝ), E t * w t) +
      ∑ j ∈ range (k + 1), c j * (j.factorial : ℂ) / ((σ : ℂ) - 1) ^ (j + 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hEint hpolyint,
      integral_finsetSum (range (k + 1)) hfi]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, integral_complex_ofReal, (hmom j).2]
    push_cast
    ring
  -- 7. conclusion
  have hσ0 : (σ : ℂ) ≠ 0 := by
    have : σ ≠ 0 := by linarith
    exact_mod_cast this
  have hEq : riemannZeta σ ^ k / σ -
      ∑ j ∈ range (k + 1), c j * (j.factorial : ℂ) / ((σ : ℂ) - 1) ^ (j + 1) =
        ∫ t in Set.Ioi (1 : ℝ), E t * w t := by
    rw [← hLs, hI, mul_div_cancel_left₀ _ hσ0, hsplit]
    ring
  rw [hEq]
  refine norm_integral_le_of_norm_le hHint ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Filter.Eventually.of_forall hbound

end TitchMellin1327
