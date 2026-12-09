import OmFinalPlan

/-!
# Proof of `OmFinalPlan.R4` from `OmFinalPlan.R3` and `OmFinalPlan.R3S`

`theorem r4_of (h3 : OmFinalPlan.R3) (h3s : OmFinalPlan.R3S) : OmFinalPlan.R4`; submit with `--uses <R3> --uses <R3S>`.
Fresh namespace `Om1634R4`; imports the frozen plan file only.

Route. For `N ≥ 1` let `d = sqf N`, `m = N/d` (by R3: `d` squarefull, `m` squarefree, `(d, m) = 1`). Then
`Ω(N) = Ω(d) + ω(m)`, `ω(N) = ω(d) + ω(m)`, so `(3/2)^{Ω(N)} 2^{ω(N)} = W(d) 3^{ω(m)} = W(d) τ₃(m)` (`τ₃ = ζ³`,
multiplicative, `τ₃(p) = 3`). Pointwise: `Λ(n) r^{Ω(n+2)} ≤ log(2X) W(d) τ₃(m)` (`N = n+2`), and
`v_w(N) r^{Ω(N)} ≤ 2 W(d) τ₃(m)` because `v_w(N) ≤ 2·2^{ω(N)}` for odd `N`, every `w` (the factor of
`v_w` at an odd prime `p ≤ w`, `p ∤ N`, is `p(p−2)/(p−1)² ≤ 1`; at `p = 2` or `p ∣ N` it is `p/(p−1) ≤ 2`).
Regrouping by `d` (`d > D0 = (log X)^80`, `d ≤ Y = ⌊3X⌋+2`, odd squarefull), `∑_{m ≤ Y/d} τ₃(m) ≤ (Y/d)(1+log Y)²`
(elementary divisor-sum bound, as `CofT3Moments1099.tau_summatory`, restated here) and
`1/d ≤ d^{−19/20}/(log X)^4`, R3S gives at most `Y (1 + log Y)² S/(log X)^4`; with `X ≥ 8` the total is
`≤ 108 S X/log X`.
-/

namespace Om1634R4

open Finset OmFinalPlan

/-! ## `τ₃` -/

/-- `τ₃ = ζ³` with natural values. -/
def tau3 (m : ℕ) : ℕ := (ArithmeticFunction.zeta ^ 3 : ArithmeticFunction ℕ) m

theorem zeta_pow_prime (k p : ℕ) (hp : p.Prime) :
    (ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) p = k := by
  induction k with
  | zero => simp [ArithmeticFunction.one_apply_ne hp.one_lt.ne']
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, hp.divisors,
      Finset.sum_pair hp.one_lt.ne, ih,
      (ArithmeticFunction.isMultiplicative_zeta.pow (k := k)).map_one]
    omega

theorem omega_eq_card (m : ℕ) : ArithmeticFunction.cardDistinctFactors m = m.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]

theorem tau3_squarefree (m : ℕ) (hm : Squarefree m) :
    3 ^ ArithmeticFunction.cardDistinctFactors m = tau3 m := by
  have hmul : (ArithmeticFunction.zeta ^ 3 : ArithmeticFunction ℕ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  unfold tau3
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  rw [hmul.map_prod_of_prime _ (fun p hp => Nat.prime_of_mem_primeFactors hp),
    Finset.prod_congr rfl (fun p hp => zeta_pow_prime 3 p (Nat.prime_of_mem_primeFactors hp)),
    Finset.prod_const, omega_eq_card]

theorem log_nat_nonneg (M : ℕ) : 0 ≤ Real.log (M : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hM)

/-- The elementary divisor-sum bound `∑_{n ≤ M} τ_{k+1}(n) ≤ M (1 + log M)^k` (the argument of
`CofT3Moments1099.tau_summatory`, restated in this namespace). -/
theorem tau_summatory (k M : ℕ) :
    (∑ n ∈ Ioc 0 M, (((ArithmeticFunction.zeta ^ (k + 1) : ArithmeticFunction ℕ) n : ℕ) : ℝ)) ≤
      (M : ℝ) * (1 + Real.log M) ^ k := by
  induction k generalizing M with
  | zero =>
    have h : ∀ n ∈ Ioc 0 M, (ArithmeticFunction.zeta ^ (0 + 1) : ArithmeticFunction ℕ) n = 1 := by
      intro n hn
      rw [zero_add, pow_one, ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (mem_Ioc.mp hn).1)]
    rw [Finset.sum_congr rfl (fun n hn => by rw [h n hn])]
    simp
  | succ k ih =>
    by_cases hm : M = 0
    · simp [hm]
    have hH : 0 ≤ 1 + Real.log (M : ℝ) := by have := log_nat_nonneg M; linarith
    have hconv : (∑ n ∈ Ioc 0 M, (ArithmeticFunction.zeta ^ (k + 1 + 1) : ArithmeticFunction ℕ) n) =
        ∑ d ∈ Ioc 0 M, ∑ n ∈ Ioc 0 (M / d), (ArithmeticFunction.zeta ^ (k + 1) : ArithmeticFunction ℕ) n := by
      have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum ArithmeticFunction.zeta
        (ArithmeticFunction.zeta ^ (k + 1)) M
      have ht : ArithmeticFunction.zeta * ArithmeticFunction.zeta ^ (k + 1) =
          ArithmeticFunction.zeta ^ (k + 1 + 1) := (pow_succ' _ _).symm
      rw [ht] at h
      rw [h]
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (by have := (mem_Ioc.mp hd).1; omega), one_mul]
    have hharm : (∑ d ∈ Ioc 0 M, 1 / (d : ℝ)) ≤ 1 + Real.log M := by
      have hset : Ioc 0 M = Icc 1 M := by ext n; simp; omega
      rw [hset]
      have h := harmonic_le_one_add_log M
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
      simpa using h
    calc
      _ = ∑ d ∈ Ioc 0 M, ∑ n ∈ Ioc 0 (M / d),
            (((ArithmeticFunction.zeta ^ (k + 1) : ArithmeticFunction ℕ) n : ℕ) : ℝ) := by
          exact_mod_cast hconv
      _ ≤ ∑ d ∈ Ioc 0 M, (M : ℝ) / (d : ℝ) * (1 + Real.log M) ^ k := by
        apply sum_le_sum
        intro d hd
        by_cases hz : M / d = 0
        · simp only [hz, Ioc_self, sum_empty]
          positivity
        have hmd : M / d ≤ M := Nat.div_le_self _ _
        have hlog : Real.log (M / d : ℕ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hmd)
        have hpow : (1 + Real.log (M / d : ℕ)) ^ k ≤ (1 + Real.log (M : ℝ)) ^ k :=
          pow_le_pow_left₀ (by have := log_nat_nonneg (M / d); linarith) (by linarith) k
        exact (ih (M / d)).trans (mul_le_mul Nat.cast_div_le hpow (by positivity) (by positivity))
      _ = (M : ℝ) * (1 + Real.log M) ^ k * ∑ d ∈ Ioc 0 M, 1 / (d : ℝ) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro d _
        ring
      _ ≤ (M : ℝ) * (1 + Real.log M) ^ k * (1 + Real.log M) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = (M : ℝ) * (1 + Real.log M) ^ (k + 1) := by ring

theorem tau3_summatory (M : ℕ) :
    (∑ m ∈ Ioc 0 M, (tau3 m : ℝ)) ≤ (M : ℝ) * (1 + Real.log M) ^ 2 :=
  tau_summatory 2 M

/-! ## The bound for `v_w` -/

/-- `v_w(N) ≤ 2 · 2^{ω(N)}` for odd `N` and every `w`. -/
theorem vw_le (w : ℝ) (N : ℕ) (hodd : Odd N) :
    SqModel.vw 2 w N ≤ 2 * 2 ^ ArithmeticFunction.cardDistinctFactors N := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hodd
  set P := (Icc 1 ⌊w⌋₊).filter Nat.Prime with hP
  have h4 : (2 : ℕ) * (2 : ℤ).natAbs = 4 := by norm_num
  have hfilt : (Icc 1 ⌊w⌋₊).filter
      (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (2 : ℤ).natAbs ∧ ¬ p ∣ N) =
      P.filter (fun p : ℕ => ¬ p ∣ 4 ∧ ¬ p ∣ N) := by
    rw [hP, Finset.filter_filter, h4]
  have hvw : SqModel.vw 2 w N = ∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1) *
      (if ¬ p ∣ 4 ∧ ¬ p ∣ N then 1 - 1 / ((p : ℝ) - 1) else 1)) := by
    have e := Finset.prod_filter (s := P) (fun p : ℕ => ¬ p ∣ 4 ∧ ¬ p ∣ N)
      (fun p : ℕ => (1 - 1 / ((p : ℝ) - 1)))
    unfold SqModel.vw Rough.cZ
    rw [hfilt, ← hP, e, ← Finset.prod_mul_distrib]
  -- each factor is at most `if p ∣ 2N then 2 else 1`
  have hfac : ∀ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) *
      (if ¬ p ∣ 4 ∧ ¬ p ∣ N then 1 - 1 / ((p : ℝ) - 1) else 1) ≤
      (if p ∣ 2 * N then (2 : ℝ) else 1) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    split_ifs with h1 h2 h2
    · -- p ∤ 4, p ∤ N, but p ∣ 2N: impossible
      exfalso
      rcases (Nat.Prime.dvd_mul hpp).mp h2 with h | h
      · exact h1.1 (Dvd.dvd.mul_right h 2)
      · exact h1.2 h
    · -- p(p-2)/(p-1)^2 ≤ 1
      rw [div_mul_eq_mul_div, div_le_one hp1]
      have : (p : ℝ) * (1 - 1 / ((p : ℝ) - 1)) = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
        field_simp
        ring
      rw [this, div_le_iff₀ hp1]
      nlinarith
    · rw [mul_one, div_le_iff₀ hp1]
      linarith
    · exfalso
      apply h2
      rcases not_and_or.mp h1 with hc | hc
      · have hc' : p ∣ 4 := not_not.mp hc
        have hp2' : p = 2 := by
          have h22 : p ∣ 2 ^ 2 := by norm_num; exact hc'
          exact (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h22)
        rw [hp2']
        exact Dvd.intro N rfl
      · exact Dvd.dvd.mul_left (not_not.mp hc) 2
  have hnonneg : ∀ p ∈ P, 0 ≤ (p : ℝ) / ((p : ℝ) - 1) *
      (if ¬ p ∣ 4 ∧ ¬ p ∣ N then 1 - 1 / ((p : ℝ) - 1) else 1) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    apply mul_nonneg (div_nonneg (by linarith) (by linarith))
    split_ifs
    · rw [sub_nonneg, div_le_one (by linarith)]
      exact hp1
    · norm_num
  rw [hvw]
  calc ∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1) *
        (if ¬ p ∣ 4 ∧ ¬ p ∣ N then 1 - 1 / ((p : ℝ) - 1) else 1))
      ≤ ∏ p ∈ P, (if p ∣ 2 * N then (2 : ℝ) else 1) := Finset.prod_le_prod₀ hnonneg hfac
    _ = ∏ p ∈ P.filter (fun p => p ∣ 2 * N), (2 : ℝ) := (Finset.prod_filter _ _).symm
    _ = 2 ^ (P.filter (fun p => p ∣ 2 * N)).card := Finset.prod_const _
    _ ≤ 2 ^ (2 * N).primeFactors.card := by
        apply pow_le_pow_right₀ (by norm_num)
        apply Finset.card_le_card
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp'.1).2, hp'.2, by omega⟩
    _ = 2 * 2 ^ ArithmeticFunction.cardDistinctFactors N := by
        rw [← omega_eq_card, ArithmeticFunction.cardDistinctFactors_mul
          ((Nat.coprime_two_left).mpr hodd), ArithmeticFunction.cardDistinctFactors_apply_prime
          Nat.prime_two, pow_add, pow_one]

/-! ## The squarefull split (from `R3`) and the pointwise bounds -/

theorem W_nonneg (d : ℕ) : 0 ≤ W d := by unfold W; positivity

theorem split_of (h3 : R3) (N : ℕ) (hN : 1 ≤ N) : IsSqfull (sqf N) ∧ Split (sqf N) N :=
  (h3 N hN (sqf N)).mpr rfl

/-- `(3/2)^{Ω(N)} 2^{ω(N)} = W(sqf N) τ₃(N / sqf N)` for `N ≥ 1`. -/
theorem key (h3 : R3) (N : ℕ) (hN : 1 ≤ N) :
    (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors N * 2 ^ ArithmeticFunction.cardDistinctFactors N =
      W (sqf N) * (tau3 (N / sqf N) : ℝ) := by
  obtain ⟨-, hdN, hsq, hcop⟩ := split_of h3 N hN
  have hN0 : N ≠ 0 := by omega
  have hNdm : N = sqf N * (N / sqf N) := (Nat.mul_div_cancel' hdN).symm
  have hd0 : sqf N ≠ 0 := by
    intro h
    rw [h] at hdN
    exact hN0 (Nat.eq_zero_of_zero_dvd hdN)
  have hm0 : N / sqf N ≠ 0 := by
    intro h
    rw [h, mul_zero] at hNdm
    exact hN0 hNdm
  have hO : ArithmeticFunction.cardFactors N = ArithmeticFunction.cardFactors (sqf N) +
      ArithmeticFunction.cardDistinctFactors (N / sqf N) := by
    conv_lhs => rw [hNdm]
    rw [ArithmeticFunction.cardFactors_mul hd0 hm0,
      (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hm0).mpr hsq]
  have ho : ArithmeticFunction.cardDistinctFactors N = ArithmeticFunction.cardDistinctFactors (sqf N) +
      ArithmeticFunction.cardDistinctFactors (N / sqf N) := by
    conv_lhs => rw [hNdm]
    rw [ArithmeticFunction.cardDistinctFactors_mul hcop]
  rw [hO, ho, ← tau3_squarefree _ hsq]
  unfold W
  push_cast
  have h3' : (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors (N / sqf N) =
      (3 / 2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors (N / sqf N) *
        2 ^ ArithmeticFunction.cardDistinctFactors (N / sqf N) := by
    rw [← mul_pow]
    norm_num
  rw [h3', pow_add, pow_add]
  ring

theorem rpow_le (h3 : R3) (N : ℕ) (hN : 1 ≤ N) (r : ℝ) (hr0 : 0 < r) (hr : r ≤ 3 / 2) :
    r ^ ArithmeticFunction.cardFactors N ≤ W (sqf N) * (tau3 (N / sqf N) : ℝ) := by
  rw [← key h3 N hN]
  calc r ^ ArithmeticFunction.cardFactors N ≤ (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors N :=
        pow_le_pow_left₀ hr0.le hr _
    _ ≤ (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors N * 2 ^ ArithmeticFunction.cardDistinctFactors N :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem vw_term_le (h3 : R3) (w : ℝ) (N : ℕ) (hN : 1 ≤ N) (hodd : Odd N) (r : ℝ) (hr0 : 0 < r)
    (hr : r ≤ 3 / 2) :
    SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N ≤
      2 * (W (sqf N) * (tau3 (N / sqf N) : ℝ)) := by
  rw [← key h3 N hN]
  calc SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N
      ≤ (2 * 2 ^ ArithmeticFunction.cardDistinctFactors N) * (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors N :=
        mul_le_mul (vw_le w N hodd) (pow_le_pow_left₀ hr0.le hr _) (by positivity) (by positivity)
    _ = 2 * ((3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors N * 2 ^ ArithmeticFunction.cardDistinctFactors N) := by
        ring

/-! ## Regrouping by the squarefull part -/

/-- The majorant `W(sqf N) τ₃(N / sqf N)`. -/
noncomputable def F (N : ℕ) : ℝ := W (sqf N) * (tau3 (N / sqf N) : ℝ)

theorem F_nonneg (N : ℕ) : 0 ≤ F N := mul_nonneg (W_nonneg _) (Nat.cast_nonneg _)

theorem regroup (h3 : R3) (S : ℝ)
    (hS : ∀ M : ℕ, ∑ d ∈ (Icc 1 M).filter (fun d : ℕ => IsSqfull d ∧ Odd d),
      W d * (d : ℝ) ^ (-(19 / 20 : ℝ)) ≤ S)
    (Y : ℕ) (D0 E : ℝ) (hE : 0 < E) (hDE : ∀ d : ℕ, D0 < (d : ℝ) → E ≤ (d : ℝ) ^ (1 / 20 : ℝ)) :
    ∑ N ∈ (Icc 1 Y).filter (fun N : ℕ => Odd N ∧ D0 < (sqf N : ℝ)), F N ≤
      (Y : ℝ) * (1 + Real.log Y) ^ 2 / E * S := by
  set A := (Icc 1 Y).filter (fun N : ℕ => Odd N ∧ D0 < (sqf N : ℝ)) with hA
  set B := ((Icc 1 Y).filter (fun d : ℕ => IsSqfull d ∧ Odd d)).filter (fun d : ℕ => D0 < (d : ℝ))
    with hB
  have hmaps : ∀ N ∈ A, sqf N ∈ B := by
    intro N hN
    rw [hA, Finset.mem_filter, Finset.mem_Icc] at hN
    obtain ⟨⟨h1, hY⟩, hodd, hD⟩ := hN
    obtain ⟨hsq, hdN, -, -⟩ := split_of h3 N h1
    have hdle : sqf N ≤ N := Nat.le_of_dvd (by omega) hdN
    have hd0 : sqf N ≠ 0 := by
      intro h
      rw [h] at hdN
      have := Nat.eq_zero_of_zero_dvd hdN
      omega
    rw [hB, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, hsq, Odd.of_dvd_nat hodd hdN⟩, hD⟩
  have hL0 : 0 ≤ 1 + Real.log (Y : ℝ) := by have := log_nat_nonneg Y; linarith
  have step2 : ∀ d ∈ B, ∑ N ∈ A.filter (fun N => sqf N = d), F N ≤
      W d * ∑ m ∈ Ioc 0 (Y / d), (tau3 m : ℝ) := by
    intro d hdB
    have hFd : ∀ N ∈ A.filter (fun N => sqf N = d), F N = W d * (tau3 (N / d) : ℝ) := by
      intro N hN
      rw [Finset.mem_filter] at hN
      unfold F
      rw [hN.2]
    rw [Finset.sum_congr rfl hFd, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (W_nonneg d)
    have hdiv : ∀ N ∈ A.filter (fun N => sqf N = d), 1 ≤ N ∧ N ≤ Y ∧ d ∣ N := by
      intro N hN
      rw [Finset.mem_filter, hA, Finset.mem_filter, Finset.mem_Icc] at hN
      obtain ⟨⟨⟨h1, hY⟩, -⟩, he⟩ := hN
      refine ⟨h1, hY, ?_⟩
      rw [← he]
      exact (split_of h3 N h1).2.1
    have hinj : Set.InjOn (fun N => N / d) (A.filter (fun N => sqf N = d) : Set ℕ) := by
      intro N hN N' hN' he
      have h1 := (hdiv N hN).2.2
      have h2 := (hdiv N' hN').2.2
      simp only at he
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, he]
    calc ∑ N ∈ A.filter (fun N => sqf N = d), (tau3 (N / d) : ℝ)
        = ∑ m ∈ (A.filter (fun N => sqf N = d)).image (fun N => N / d), (tau3 m : ℝ) :=
          (Finset.sum_image (f := fun m => (tau3 m : ℝ)) hinj).symm
      _ ≤ ∑ m ∈ Ioc 0 (Y / d), (tau3 m : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hm
            obtain ⟨h1, hY, hdN⟩ := hdiv N hN
            have hd1 : 0 < d := Nat.pos_of_dvd_of_pos hdN (by omega)
            rw [Finset.mem_Ioc]
            exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdN) hd1, Nat.div_le_div_right hY⟩
          · intro m _ _
            exact Nat.cast_nonneg _
  have step3 : ∀ d ∈ B, W d * ∑ m ∈ Ioc 0 (Y / d), (tau3 m : ℝ) ≤
      (Y : ℝ) * (1 + Real.log Y) ^ 2 / E * (W d * (d : ℝ) ^ (-(19 / 20 : ℝ))) := by
    intro d hdB
    have hdB' := hdB
    rw [hB, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hdB'
    have hd1 : 1 ≤ d := hdB'.1.1.1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hE' : E ≤ (d : ℝ) ^ (1 / 20 : ℝ) := hDE d hdB'.2
    have hlog : (1 + Real.log ((Y / d : ℕ) : ℝ)) ^ 2 ≤ (1 + Real.log (Y : ℝ)) ^ 2 := by
      have h0 := log_nat_nonneg (Y / d)
      have hle : Real.log ((Y / d : ℕ) : ℝ) ≤ Real.log (Y : ℝ) := by
        rcases Nat.eq_zero_or_pos (Y / d) with hz | hz
        · rw [hz]
          simpa using log_nat_nonneg Y
        · exact Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast Nat.div_le_self Y d)
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hsum : ∑ m ∈ Ioc 0 (Y / d), (tau3 m : ℝ) ≤ (Y : ℝ) / d * (1 + Real.log (Y : ℝ)) ^ 2 :=
      (tau3_summatory (Y / d)).trans
        (mul_le_mul Nat.cast_div_le hlog (by positivity) (by positivity))
    have hinv : (1 : ℝ) / d ≤ (d : ℝ) ^ (-(19 / 20 : ℝ)) / E := by
      have e1 : (1 : ℝ) / d = (d : ℝ) ^ (-(19 / 20 : ℝ)) / (d : ℝ) ^ (1 / 20 : ℝ) := by
        rw [← Real.rpow_sub hdpos]
        norm_num
        rw [Real.rpow_neg_one, inv_eq_one_div]
      rw [e1]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hdpos.le _) hE hE'
    calc W d * ∑ m ∈ Ioc 0 (Y / d), (tau3 m : ℝ)
        ≤ W d * ((Y : ℝ) / d * (1 + Real.log (Y : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hsum (W_nonneg d)
      _ = (Y : ℝ) * (1 + Real.log Y) ^ 2 * W d * (1 / d) := by ring
      _ ≤ (Y : ℝ) * (1 + Real.log Y) ^ 2 * W d * ((d : ℝ) ^ (-(19 / 20 : ℝ)) / E) :=
          mul_le_mul_of_nonneg_left hinv (by have := W_nonneg d; positivity)
      _ = (Y : ℝ) * (1 + Real.log Y) ^ 2 / E * (W d * (d : ℝ) ^ (-(19 / 20 : ℝ))) := by ring
  have hBsub : B ⊆ (Icc 1 Y).filter (fun d : ℕ => IsSqfull d ∧ Odd d) := Finset.filter_subset _ _
  have hBS : ∑ d ∈ B, W d * (d : ℝ) ^ (-(19 / 20 : ℝ)) ≤ S :=
    (Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun d _ _ =>
      mul_nonneg (W_nonneg d) (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans (hS Y)
  calc ∑ N ∈ A, F N = ∑ d ∈ B, ∑ N ∈ A.filter (fun N => sqf N = d), F N :=
        (Finset.sum_fiberwise_of_maps_to hmaps F).symm
    _ ≤ ∑ d ∈ B, W d * ∑ m ∈ Ioc 0 (Y / d), (tau3 m : ℝ) := Finset.sum_le_sum step2
    _ ≤ ∑ d ∈ B, (Y : ℝ) * (1 + Real.log Y) ^ 2 / E * (W d * (d : ℝ) ^ (-(19 / 20 : ℝ))) :=
        Finset.sum_le_sum step3
    _ = (Y : ℝ) * (1 + Real.log Y) ^ 2 / E * ∑ d ∈ B, W d * (d : ℝ) ^ (-(19 / 20 : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (Y : ℝ) * (1 + Real.log Y) ^ 2 / E * S :=
        mul_le_mul_of_nonneg_left hBS (by positivity)

/-! ## `R4` -/

theorem log_ge_two (X : ℝ) (hX : 8 ≤ X) : 2 ≤ Real.log X := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [h2]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

/-- `OmFinalPlan.R4` from `R3` and `R3S`, with `C = 108 S` and `X0 = 8`. -/
theorem r4_of (h3 : R3) (h3s : R3S) : R4 := by
  obtain ⟨S, hS⟩ := h3s
  have hS0 : 0 ≤ S := by simpa using hS 0
  refine ⟨108 * S, 8, ?_⟩
  intro X hX r w hr0 hr hw
  have hX0 : 0 < X := by linarith
  have hL2 : 2 ≤ Real.log X := log_ge_two X hX
  set L := Real.log X with hLdef
  have hL0 : 0 < L := by linarith
  set D0 : ℝ := L ^ (80 : ℕ) with hD0
  set Y : ℕ := ⌊3 * X⌋₊ + 2 with hY
  have hE : 0 < L ^ 4 := by positivity
  have hDE : ∀ d : ℕ, D0 < (d : ℝ) → L ^ 4 ≤ (d : ℝ) ^ (1 / 20 : ℝ) := by
    intro d hd
    have e : (D0 : ℝ) ^ (1 / 20 : ℝ) = L ^ 4 := by
      rw [hD0, ← Real.rpow_natCast L 80, ← Real.rpow_mul hL0.le,
        show ((80 : ℕ) : ℝ) * (1 / 20) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) hd.le (by norm_num)
  have hreg := regroup h3 S hS Y D0 (L ^ 4) hE hDE
  set SA := ∑ N ∈ (Icc 1 Y).filter (fun N : ℕ => Odd N ∧ D0 < (sqf N : ℝ)), F N with hSA
  have hSA0 : 0 ≤ SA := Finset.sum_nonneg (fun N _ => F_nonneg N)
  have hfl8 : 8 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hfl23 : ⌊2 * X⌋₊ ≤ ⌊3 * X⌋₊ := Nat.floor_le_floor (by linarith)
  -- the first sum
  have h1 : ∑ n ∈ (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
        (fun n : ℕ => n.Prime ∧ Real.log X ^ (80 : ℕ) < (sqf (n + 2) : ℝ)),
        ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
      Real.log (2 * X) * SA := by
    set F1 := (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
        (fun n : ℕ => n.Prime ∧ Real.log X ^ (80 : ℕ) < (sqf (n + 2) : ℝ)) with hF1
    have hpt : ∀ n ∈ F1, ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
        Real.log (2 * X) * F (n + 2) := by
      intro n hn
      rw [hF1, Finset.mem_filter, Finset.mem_Ioc] at hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hn2 : (n : ℝ) ≤ 2 * X := (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le (by linarith))
      have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log (2 * X) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hn2)
      exact mul_le_mul hΛ (rpow_le h3 (n + 2) (by omega) r hr0 hr) (by positivity)
        (Real.log_nonneg (by linarith))
    have hinj : Set.InjOn (fun n : ℕ => n + 2) (F1 : Set ℕ) := by
      intro a _ b _ he
      simp only at he
      omega
    have hsub : F1.image (fun n : ℕ => n + 2) ⊆
        (Icc 1 Y).filter (fun N : ℕ => Odd N ∧ D0 < (sqf N : ℝ)) := by
      intro N hN
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hN
      rw [hF1, Finset.mem_filter, Finset.mem_Ioc] at hn
      have hodd : Odd n := hn.2.1.odd_of_ne_two (by omega)
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_, hn.2.2⟩
      exact hodd.add_even even_two
    calc ∑ n ∈ F1, ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2)
        ≤ ∑ n ∈ F1, Real.log (2 * X) * F (n + 2) := Finset.sum_le_sum hpt
      _ = Real.log (2 * X) * ∑ N ∈ F1.image (fun n : ℕ => n + 2), F N := by
          rw [Finset.sum_image (f := F) hinj, Finset.mul_sum]
      _ ≤ Real.log (2 * X) * SA :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun N _ _ => F_nonneg N)) (Real.log_nonneg (by linarith))
  -- the second sum
  have h2 : ∑ N ∈ (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter
        (fun N : ℕ => Odd N ∧ Real.log X ^ (80 : ℕ) < (sqf N : ℝ)),
        SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N ≤ 2 * SA := by
    set F2 := (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter
        (fun N : ℕ => Odd N ∧ Real.log X ^ (80 : ℕ) < (sqf N : ℝ)) with hF2
    have hsub : F2 ⊆ (Icc 1 Y).filter (fun N : ℕ => Odd N ∧ D0 < (sqf N : ℝ)) := by
      intro N hN
      rw [hF2, Finset.mem_filter, Finset.mem_Ioc] at hN
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hN.2⟩
    calc ∑ N ∈ F2, SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N
        ≤ ∑ N ∈ F2, 2 * F N := by
          apply Finset.sum_le_sum
          intro N hN
          rw [hF2, Finset.mem_filter, Finset.mem_Ioc] at hN
          exact vw_term_le h3 w N (by omega) hN.2.1 r hr0 hr
      _ = 2 * ∑ N ∈ F2, F N := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * SA := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun N _ _ => F_nonneg N)) (by norm_num)
  -- the numerics
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hA : Real.log (2 * X) + 2 ≤ 3 * L := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    linarith
  have hYle : (Y : ℝ) ≤ 4 * X := by
    rw [hY]
    push_cast
    have := Nat.floor_le (show 0 ≤ 3 * X by linarith)
    linarith
  have hY1 : (1 : ℝ) ≤ Y := by
    rw [hY]
    push_cast
    have : (0 : ℝ) ≤ (⌊3 * X⌋₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hlogY : 1 + Real.log (Y : ℝ) ≤ 3 * L := by
    have h4 : Real.log (Y : ℝ) ≤ Real.log (4 * X) := Real.log_le_log (by linarith) hYle
    rw [Real.log_mul (by norm_num) hX0.ne'] at h4
    have h4' : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlogY0 : 0 ≤ 1 + Real.log (Y : ℝ) := by
    have := Real.log_nonneg hY1
    linarith
  have htot : Real.log (2 * X) * SA + 2 * SA ≤ 108 * S * X / L := by
    have hb : SA ≤ (Y : ℝ) * (1 + Real.log Y) ^ 2 / L ^ 4 * S := hreg
    have hc : (Y : ℝ) * (1 + Real.log Y) ^ 2 ≤ (4 * X) * (3 * L) ^ 2 :=
      mul_le_mul hYle (pow_le_pow_left₀ hlogY0 hlogY 2) (by positivity) (by positivity)
    have hd : SA ≤ (4 * X) * (3 * L) ^ 2 / L ^ 4 * S := by
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ hS0)
      exact div_le_div_of_nonneg_right hc hE.le
    have he : (Real.log (2 * X) + 2) * SA ≤ (3 * L) * ((4 * X) * (3 * L) ^ 2 / L ^ 4 * S) :=
      mul_le_mul hA hd hSA0 (by positivity)
    have hf : (3 * L) * ((4 * X) * (3 * L) ^ 2 / L ^ 4 * S) = 108 * S * X / L := by
      field_simp
      ring
    nlinarith
  calc _ ≤ Real.log (2 * X) * SA + 2 * SA := add_le_add h1 h2
    _ ≤ 108 * S * X / L := htot

end Om1634R4
