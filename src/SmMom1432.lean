import SqModelPlan

/-! Gate proof of `SqPlan.SmoothMoment` (node n82). No `--uses`.

With `t = ε − 1`, `ε = L^{−θ}/2`, `L = log x ≥ 1` (`x0 = e`), the function `f(m) = τ(m) m^t` is multiplicative on
coprime arguments with `f(1) = 1` and `f(p^n) = (n+1) u_p^n`, `u_p = p^t < 1`. The Euler product over the finite set
`BB` (`EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum`) bounds the finite sum by
`∏_{p ∈ BB} (1 − u_p)^{−2}`. On `BB`, `p^ε ≤ e^{1/2} ≤ 5/3`, so `u_p ≤ (5/3)/p ≤ 5/6`, and `(1 − u)^{−2} ≤ exp(12 u)`
for `0 ≤ u ≤ 5/6`. Hence the sum is at most `exp(20 ∑_{BB} 1/p) ≤ exp(20 Kb log L) = L^{20 Kb} ≤ C L^C` with
`C = 20 Kb + 1`, for every real `Z`. -/

namespace SmMom1432

open Finset

/-- `ft t m = τ(m) m^t`. -/
noncomputable def ft (t : ℝ) (m : ℕ) : ℝ := (m.divisors.card : ℝ) * (m : ℝ) ^ t

lemma ft_one (t : ℝ) : ft t 1 = 1 := by
  simp [ft]

lemma ft_mul (t : ℝ) {m n : ℕ} (h : Nat.Coprime m n) : ft t (m * n) = ft t m * ft t n := by
  unfold ft
  rw [Nat.Coprime.card_divisors_mul h, Nat.cast_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

lemma ft_nonneg (t : ℝ) (m : ℕ) : 0 ≤ ft t m :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma ft_prime_pow (t : ℝ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ft t (p ^ n) = ((n : ℝ) + 1) * ((p : ℝ) ^ t) ^ n := by
  unfold ft
  rw [Nat.divisors_prime_pow hp n, Finset.card_map, Finset.card_range, Nat.cast_pow,
    Real.rpow_pow_comm (Nat.cast_nonneg p) t n]
  push_cast
  ring

/-- `∑ (n+1) u^n = (1 − u)^{−2}` for `0 ≤ u < 1`. -/
lemma hasSum_local (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * u ^ n) (1 / (1 - u) ^ 2) := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := u)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu1)
  have h2 := hasSum_geometric_of_lt_one hu0 hu1
  have h3 := h1.add h2
  have hne : (1 - u) ≠ 0 := ne_of_gt (by linarith)
  convert h3 using 1
  · funext n; ring
  · field_simp
    ring

/-- `(1 − u)^{−2} ≤ exp(12 u)` for `0 ≤ u ≤ 5/6`. -/
lemma factor_bound (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 5 / 6) : 1 / (1 - u) ^ 2 ≤ Real.exp (12 * u) := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 1 + 6 * u ≤ Real.exp (6 * u) := by linarith [Real.add_one_le_exp (6 * u)]
  have h3 : 1 ≤ (1 + 6 * u) * (1 - u) := by nlinarith
  have h4 : 1 / (1 - u) ≤ 1 + 6 * u := by rw [div_le_iff₀ h1]; linarith
  have h5 : 0 ≤ 1 / (1 - u) := le_of_lt (by positivity)
  have h6 : Real.exp (12 * u) = Real.exp (6 * u) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [h6, one_div, ← inv_pow, ← one_div]
  exact pow_le_pow_left₀ h5 (le_trans h4 h2) 2

/-- `e^{1/2} ≤ 5/3`. -/
lemma exp_half_le : Real.exp (1 / 2) ≤ 5 / 3 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

theorem smooth_moment : SqPlan.SmoothMoment := by
  intro θ Kb hθ hKb
  refine ⟨20 * Kb + 1, Real.exp 1, ?_⟩
  intro x hx BB hBB hsum Z
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  set L := Real.log x with hLdef
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  set t := L ^ (-θ) / 2 - 1 with htdef
  have hLθ : L ^ θ * L ^ (-θ) = 1 := by
    rw [Real.rpow_neg hL0.le, mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hL0 θ))]
  have hε0 : 0 ≤ L ^ (-θ) / 2 := by have := Real.rpow_pos_of_pos hL0 (-θ); linarith
  have hε1 : L ^ (-θ) / 2 ≤ 1 / 2 := by
    have : L ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    linarith
  have ht0 : t < 0 := by rw [htdef]; linarith
  -- bounds on `u_p = p^t`
  have hu0 : ∀ p : ℕ, 0 ≤ (p : ℝ) ^ t := fun p => Real.rpow_nonneg (Nat.cast_nonneg p) t
  have hu1 : ∀ p : ℕ, p.Prime → (p : ℝ) ^ t < 1 := fun p hp =>
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) ht0
  have hup : ∀ p ∈ BB, (p : ℝ) ^ t ≤ (5 / 3) / (p : ℝ) := by
    intro p hp
    have hpp := (hBB p hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlogp : Real.log p ≤ L ^ θ := by
      have := Real.log_le_log hp0 (hBB p hp).2
      rwa [Real.log_exp] at this
    have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hpe : (p : ℝ) ^ (L ^ (-θ) / 2) ≤ 5 / 3 := by
      rw [Real.rpow_def_of_pos hp0]
      refine le_trans (Real.exp_le_exp.2 ?_) exp_half_le
      calc Real.log p * (L ^ (-θ) / 2) ≤ L ^ θ * (L ^ (-θ) / 2) :=
            mul_le_mul_of_nonneg_right hlogp hε0
        _ = 1 / 2 := by rw [mul_div_assoc', hLθ]
    rw [htdef, Real.rpow_sub hp0, Real.rpow_one]
    gcongr
  have hu56 : ∀ p ∈ BB, (p : ℝ) ^ t ≤ 5 / 6 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hBB p hp).1.two_le
    calc (p : ℝ) ^ t ≤ (5 / 3) / (p : ℝ) := hup p hp
      _ ≤ (5 / 3) / 2 := by gcongr
      _ = 5 / 6 := by norm_num
  -- the Euler product over `BB`
  have hsumm : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖ft t (p ^ n)‖) := by
    intro p hp
    have hcongr : (fun n : ℕ => ‖ft t (p ^ n)‖) = fun n : ℕ => ((n : ℝ) + 1) * ((p : ℝ) ^ t) ^ n := by
      funext n
      rw [Real.norm_eq_abs, abs_of_nonneg (ft_nonneg t _), ft_prime_pow t hp n]
    rw [hcongr]
    exact (hasSum_local _ (hu0 p) (hu1 p hp)).summable
  have hEP := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := ft t) (ft_one t) (fun h => ft_mul t h) hsumm BB
  have hInd := (hasSum_subtype_iff_indicator (f := ft t) (s := Nat.factoredNumbers BB)).1 hEP.2
  -- the finite sum is a partial sum of the Euler product
  have hle :
      ∑ m ∈ (Icc 1 ⌊Z⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB),
          (m.divisors.card : ℝ) * (m : ℝ) ^ t ≤
        ∏ p ∈ BB with p.Prime, ∑' n : ℕ, ft t (p ^ n) := by
    refine le_trans (le_of_eq ?_) (sum_le_hasSum
      ((Icc 1 ⌊Z⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB))
      (fun m _ => Set.indicator_nonneg (fun m _ => ft_nonneg t m) m) hInd)
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hmem : m ∈ Nat.factoredNumbers BB :=
      Nat.mem_factoredNumbers_of_primeFactors_subset (by omega) (fun p hp => hm.2 p hp)
    rw [Set.indicator_of_mem hmem]
    rfl
  -- the local factors
  have hfilt : BB.filter (fun p => p.Prime) = BB := Finset.filter_true_of_mem (fun p hp => (hBB p hp).1)
  have hprod : ∏ p ∈ BB with p.Prime, ∑' n : ℕ, ft t (p ^ n) ≤ ∏ p ∈ BB, Real.exp (12 * (p : ℝ) ^ t) := by
    rw [hfilt]
    refine Finset.prod_le_prod₀ (fun p _ => tsum_nonneg (fun n => ft_nonneg t _)) (fun p hp => ?_)
    have hpp := (hBB p hp).1
    have hcongr : (fun n : ℕ => ft t (p ^ n)) = fun n : ℕ => ((n : ℝ) + 1) * ((p : ℝ) ^ t) ^ n :=
      funext (ft_prime_pow t hpp)
    rw [hcongr, (hasSum_local _ (hu0 p) (hu1 p hpp)).tsum_eq]
    exact factor_bound _ (hu0 p) (hu56 p hp)
  -- the exponent
  have hexp : ∑ p ∈ BB, 12 * (p : ℝ) ^ t ≤ 20 * Kb * Real.log L := by
    calc ∑ p ∈ BB, 12 * (p : ℝ) ^ t ≤ ∑ p ∈ BB, 20 * ((1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have := hup p hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast (hBB p hp).1.pos
          calc 12 * (p : ℝ) ^ t ≤ 12 * ((5 / 3) / (p : ℝ)) := by linarith
            _ = 20 * ((1 : ℝ) / (p : ℝ)) := by field_simp; norm_num
      _ = 20 * ∑ p ∈ BB, (1 : ℝ) / (p : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 20 * (Kb * Real.log L) := by linarith
      _ = 20 * Kb * Real.log L := by ring
  have hfinal : ∏ p ∈ BB, Real.exp (12 * (p : ℝ) ^ t) ≤ L ^ (20 * Kb) := by
    rw [← Real.exp_sum, Real.rpow_def_of_pos hL0]
    exact Real.exp_le_exp.2 (by linarith)
  have hpow : L ^ (20 * Kb) ≤ (20 * Kb + 1) * L ^ (20 * Kb + 1) := by
    have h1 : L ^ (20 * Kb) ≤ L ^ (20 * Kb + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : 0 ≤ L ^ (20 * Kb + 1) := Real.rpow_nonneg hL0.le _
    nlinarith
  linarith

end SmMom1432
