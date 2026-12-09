import O1393Lem

/-!
# `SqTwistPlan.MeanFromLam` (node n27, (T2)) from `Hyperbola` (n19) and `MertensLam` (n20), unit

Constants (a ≥ 1 real, `Cm` the constant of `MertensLam`): `θ = 1/(8a)`, `L0 = 8 (a + 3 Cm + K a)`,
`P = (8a)^{a+1}`, `C_a = max (L0^a) (6 P)`, `M = C_a M0`. Integer claim `|S(N)| ≤ M N (log N)^{-a}`
for `N ≥ 2` by strong induction; for `log N > L0`: `S(N) log N = A + B + R` with
`|A| ≤ (16/7) M W (θ L + Cm)`, `|B| ≤ M0 P W (L + 2)/L`, `|R| ≤ M K W`, `W = N L^{-a}`.
-/

namespace Opus1393

open Finset

/-- The small-`d` sum of the hyperbola cut, `D = exp (log N / (8a)) = N^θ`. -/
lemma boundA {a Cm M : ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M) (lam f : ℕ → ℂ) (N : ℕ)
    (hlam : ∀ n : ℕ, ‖lam n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n)
    (hmert : ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) - Real.log x| ≤ Cm)
    (hL : 8 * a ≤ Real.log N)
    (IH : ∀ k : ℕ, 2 ≤ k → k < N → ‖∑ n ∈ Icc 1 k, f n‖ ≤ M * (k * Real.log k ^ (-a))) :
    ‖∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊,
        lam d * ∑ m ∈ Icc 1 ⌊(N : ℝ) / (d : ℝ)⌋₊, f m‖ ≤
      16 / 7 * M * (N * Real.log N ^ (-a)) * (Real.log N / (8 * a) + Cm) := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < Real.log N := by linarith
  have hN1 : (1 : ℝ) < N := by
    by_contra h
    push Not at h
    have : Real.log N ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) h
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hD1 : 1 ≤ Real.exp (Real.log N / (8 * a)) := Real.one_le_exp (by positivity)
  have hmD : ∑ n ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊,
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤ Real.log N / (8 * a) + Cm := by
    have h := hmert _ hD1
    rw [Real.log_exp] at h
    linarith [le_abs_self (∑ n ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊,
      ArithmeticFunction.vonMangoldt n / (n : ℝ) - Real.log N / (8 * a))]
  have hr := bernoulli78 ha
  have hW0 : 0 ≤ (N : ℝ) * Real.log N ^ (-a) := by positivity
  -- `(1 - θ) L ≥ 7a` and `((1 - θ) L)^{-a} ≤ (8/7) L^{-a}`
  have hθL : 7 * a ≤ (1 - 1 / (8 * a)) * Real.log N := by
    have : (1 - 1 / (8 * a)) * Real.log N = Real.log N - Real.log N / (8 * a) := by
      field_simp
    rw [this]
    have : Real.log N / (8 * a) ≤ Real.log N / 8 :=
      div_le_div_of_nonneg_left hL0.le (by norm_num) (by linarith)
    linarith
  have hθpos : 0 < 1 - 1 / (8 * a) := by
    have : 1 / (8 * a) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hrL : ((1 - 1 / (8 * a)) * Real.log N) ^ (-a) ≤ 8 / 7 * Real.log N ^ (-a) := by
    rw [Real.mul_rpow hθpos.le hL0.le, Real.rpow_neg (by positivity),
      Real.rpow_neg hL0.le]
    have hLa : 0 < Real.log N ^ a := Real.rpow_pos_of_pos hL0 a
    have h78 : ((1 - 1 / (8 * a)) ^ a)⁻¹ ≤ 8 / 7 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    gcongr
  have hterm : ∀ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊,
      ‖lam d * ∑ m ∈ Icc 1 ⌊(N : ℝ) / (d : ℝ)⌋₊, f m‖ ≤
        16 / 7 * M * (N * Real.log N ^ (-a)) * (ArithmeticFunction.vonMangoldt d / d) := by
    intro d hd
    rw [mem_Icc] at hd
    rcases Nat.lt_or_ge d 2 with h1 | h2
    · have hd1 : d = 1 := by omega
      subst hd1
      have hl1 : lam 1 = 0 := by
        have := hlam 1
        rw [ArithmeticFunction.vonMangoldt_apply_one, mul_zero] at this
        exact norm_le_zero_iff.mp this
      simp [hl1]
    · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast h2
      have hdpos : (0 : ℝ) < d := by linarith
      have hdD : (d : ℝ) ≤ Real.exp (Real.log N / (8 * a)) :=
        le_trans (Nat.cast_le.mpr hd.2) (Nat.floor_le (by positivity))
      rw [Nat.floor_div_eq_div, norm_mul]
      -- `j = N / d`
      have hjle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
      have hjgt : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) / d)
        rw [Nat.floor_div_eq_div] at this
        linarith
      -- `N/d ≥ N/D = exp ((1-θ) L) ≥ exp (7a)`
      have hNd : Real.exp ((1 - 1 / (8 * a)) * Real.log N) ≤ (N : ℝ) / d := by
        have e : Real.exp ((1 - 1 / (8 * a)) * Real.log N) =
            (N : ℝ) / Real.exp (Real.log N / (8 * a)) := by
          rw [show (1 - 1 / (8 * a)) * Real.log N = Real.log N - Real.log N / (8 * a) by
            field_simp, Real.exp_sub, Real.exp_log hNpos]
        rw [e]
        exact div_le_div_of_nonneg_left hNpos.le hdpos hdD
      have h7 : Real.exp (7 * a) ≤ (N : ℝ) / d :=
        le_trans (Real.exp_le_exp.mpr hθL) hNd
      have hea : Real.exp a + 1 ≤ Real.exp (7 * a) := by
        have e : Real.exp (7 * a) = Real.exp a * Real.exp (6 * a) := by
          rw [← Real.exp_add]; ring_nf
        have h6 : 1 + 6 * a ≤ Real.exp (6 * a) := by linarith [Real.add_one_le_exp (6 * a)]
        have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha0.le
        nlinarith
      have hja : Real.exp a ≤ ((N / d : ℕ) : ℝ) := by linarith
      have hj2 : 2 ≤ N / d := by
        have : (2 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by linarith [Real.add_one_le_exp a]
        exact_mod_cast this
      have hjN : N / d < N := Nat.div_lt_self (by exact_mod_cast hNpos) (by omega)
      have hS := IH (N / d) hj2 hjN
      have hmono := mono_phi ha0 hja hjle
      -- `log (N/d) ≥ (1-θ) L`
      have hlogNd : (1 - 1 / (8 * a)) * Real.log N ≤ Real.log ((N : ℝ) / d) := by
        have := Real.log_le_log (Real.exp_pos _) hNd
        rwa [Real.log_exp] at this
      have hpow : Real.log ((N : ℝ) / d) ^ (-a) ≤ 8 / 7 * Real.log N ^ (-a) :=
        le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hlogNd (by linarith)) hrL
      have hSd : ‖∑ m ∈ Icc 1 (N / d), f m‖ ≤ M * ((N : ℝ) / d * (8 / 7 * Real.log N ^ (-a))) := by
        calc ‖∑ m ∈ Icc 1 (N / d), f m‖ ≤ M * (((N / d : ℕ) : ℝ) * Real.log ((N / d : ℕ) : ℝ) ^ (-a)) := hS
          _ ≤ M * ((N : ℝ) / d * Real.log ((N : ℝ) / d) ^ (-a)) := by gcongr
          _ ≤ M * ((N : ℝ) / d * (8 / 7 * Real.log N ^ (-a))) := by gcongr
      calc ‖lam d‖ * ‖∑ m ∈ Icc 1 (N / d), f m‖
          ≤ (2 * ArithmeticFunction.vonMangoldt d) * (M * ((N : ℝ) / d * (8 / 7 * Real.log N ^ (-a)))) :=
            mul_le_mul (hlam d) hSd (norm_nonneg _) (by
              have := ArithmeticFunction.vonMangoldt_nonneg (n := d); positivity)
        _ = 16 / 7 * M * (N * Real.log N ^ (-a)) * (ArithmeticFunction.vonMangoldt d / d) := by
            ring
  calc ‖∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊,
        lam d * ∑ m ∈ Icc 1 ⌊(N : ℝ) / (d : ℝ)⌋₊, f m‖
      ≤ ∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊,
        ‖lam d * ∑ m ∈ Icc 1 ⌊(N : ℝ) / (d : ℝ)⌋₊, f m‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊,
        16 / 7 * M * (N * Real.log N ^ (-a)) * (ArithmeticFunction.vonMangoldt d / d) :=
        sum_le_sum hterm
    _ = 16 / 7 * M * (N * Real.log N ^ (-a)) * ∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊,
        ArithmeticFunction.vonMangoldt d / d := by rw [mul_sum]
    _ ≤ 16 / 7 * M * (N * Real.log N ^ (-a)) * (Real.log N / (8 * a) + Cm) := by
        gcongr

/-- The large-`d` sum of the hyperbola cut. -/
lemma boundB {a M0 : ℝ} (ha : 1 ≤ a) (hM0 : 0 ≤ M0) (lam f : ℕ → ℂ) (N : ℕ)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (hpsi : ∀ t : ℝ, 2 ≤ t → ‖∑ d ∈ Icc 1 ⌊t⌋₊, lam d‖ ≤ M0 * t * Real.log t ^ (-(a + 1)))
    (hL : 8 * a ≤ Real.log N) :
    ‖∑ m ∈ Icc 1 ⌊(N : ℝ) / Real.exp (Real.log N / (8 * a))⌋₊,
        f m * (∑ d ∈ Icc 1 ⌊(N : ℝ) / (m : ℝ)⌋₊, lam d -
          ∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊, lam d)‖ ≤
      M0 * (8 * a) ^ (a + 1) * (N * Real.log N ^ (-a)) * ((Real.log N + 2) / Real.log N) := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < Real.log N := by linarith
  have hN1 : (1 : ℝ) < N := by
    by_contra h
    push Not at h
    have : Real.log N ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) h
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hθL1 : 1 ≤ Real.log N / (8 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hD2 : 2 ≤ Real.exp (Real.log N / (8 * a)) := by
    have := Real.add_one_le_exp (Real.log N / (8 * a)); linarith
  have hDpos : 0 < Real.exp (Real.log N / (8 * a)) := Real.exp_pos _
  -- `(L/(8a))^{-(a+1)} = P L^{-a} / L`
  have hpow : (Real.log N / (8 * a)) ^ (-(a + 1)) =
      (8 * a) ^ (a + 1) * (Real.log N ^ (-a) / Real.log N) := by
    rw [Real.div_rpow hL0.le (by positivity), Real.rpow_neg hL0.le, Real.rpow_neg (by positivity),
      Real.rpow_neg hL0.le, Real.rpow_add_one hL0.ne']
    field_simp
  set Q := M0 * ((8 * a) ^ (a + 1) * (Real.log N ^ (-a) / Real.log N)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hterm : ∀ m ∈ Icc 1 ⌊(N : ℝ) / Real.exp (Real.log N / (8 * a))⌋₊,
      ‖f m * (∑ d ∈ Icc 1 ⌊(N : ℝ) / (m : ℝ)⌋₊, lam d -
          ∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊, lam d)‖ ≤
        Q * ((N : ℝ) * (1 / (m : ℝ)) + Real.exp (Real.log N / (8 * a))) := by
    intro m hm
    rw [mem_Icc] at hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
    have hmpos : (0 : ℝ) < m := by linarith
    have hmX : (m : ℝ) ≤ (N : ℝ) / Real.exp (Real.log N / (8 * a)) :=
      le_trans (Nat.cast_le.mpr hm.2) (Nat.floor_le (by positivity))
    have hDm : Real.exp (Real.log N / (8 * a)) ≤ (N : ℝ) / m := by
      rw [le_div_iff₀ hmpos, mul_comm]
      rwa [le_div_iff₀ hDpos] at hmX
    have hNm2 : 2 ≤ (N : ℝ) / m := le_trans hD2 hDm
    have hlogNm : Real.log N / (8 * a) ≤ Real.log ((N : ℝ) / m) := by
      have := Real.log_le_log hDpos hDm
      rwa [Real.log_exp] at this
    have h1 : ‖∑ d ∈ Icc 1 ⌊(N : ℝ) / (m : ℝ)⌋₊, lam d‖ ≤ Q * ((N : ℝ) * (1 / (m : ℝ))) := by
      calc ‖∑ d ∈ Icc 1 ⌊(N : ℝ) / (m : ℝ)⌋₊, lam d‖
          ≤ M0 * ((N : ℝ) / m) * Real.log ((N : ℝ) / m) ^ (-(a + 1)) := hpsi _ hNm2
        _ ≤ M0 * ((N : ℝ) / m) * (Real.log N / (8 * a)) ^ (-(a + 1)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos hθL1) hlogNm (by linarith))
              (by positivity)
        _ = Q * ((N : ℝ) * (1 / (m : ℝ))) := by rw [hpow, hQ]; ring
    have h2 : ‖∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊, lam d‖ ≤
        Q * Real.exp (Real.log N / (8 * a)) := by
      calc ‖∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊, lam d‖
          ≤ M0 * Real.exp (Real.log N / (8 * a)) *
              Real.log (Real.exp (Real.log N / (8 * a))) ^ (-(a + 1)) := hpsi _ hD2
        _ = Q * Real.exp (Real.log N / (8 * a)) := by rw [Real.log_exp, hpow, hQ]; ring
    calc ‖f m * (∑ d ∈ Icc 1 ⌊(N : ℝ) / (m : ℝ)⌋₊, lam d -
          ∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊, lam d)‖
        = ‖f m‖ * ‖∑ d ∈ Icc 1 ⌊(N : ℝ) / (m : ℝ)⌋₊, lam d -
          ∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊, lam d‖ := norm_mul _ _
      _ ≤ 1 * (‖∑ d ∈ Icc 1 ⌊(N : ℝ) / (m : ℝ)⌋₊, lam d‖ +
          ‖∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊, lam d‖) :=
          mul_le_mul (hf m) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ Q * ((N : ℝ) * (1 / (m : ℝ)) + Real.exp (Real.log N / (8 * a))) := by
          rw [one_mul, mul_add]; exact add_le_add h1 h2
  -- the outer sum
  have hX1 : 1 ≤ (N : ℝ) / Real.exp (Real.log N / (8 * a)) := by
    rw [le_div_iff₀ hDpos, one_mul]
    calc Real.exp (Real.log N / (8 * a)) ≤ Real.exp (Real.log N) := by
          apply Real.exp_le_exp.mpr
          rw [div_le_iff₀ (by positivity)]; nlinarith
      _ = N := Real.exp_log hNpos
  have hlogX : Real.log ((N : ℝ) / Real.exp (Real.log N / (8 * a))) ≤ Real.log N := by
    rw [Real.log_div hNpos.ne' hDpos.ne', Real.log_exp]
    have : 0 ≤ Real.log N / (8 * a) := by positivity
    linarith
  have hharm := harmonic_le hX1
  have hcard : (⌊(N : ℝ) / Real.exp (Real.log N / (8 * a))⌋₊ : ℝ) *
      Real.exp (Real.log N / (8 * a)) ≤ N := by
    have := Nat.floor_le (le_trans zero_le_one hX1)
    rw [le_div_iff₀ hDpos] at this
    exact this
  calc ‖∑ m ∈ Icc 1 ⌊(N : ℝ) / Real.exp (Real.log N / (8 * a))⌋₊,
        f m * (∑ d ∈ Icc 1 ⌊(N : ℝ) / (m : ℝ)⌋₊, lam d -
          ∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊, lam d)‖
      ≤ ∑ m ∈ Icc 1 ⌊(N : ℝ) / Real.exp (Real.log N / (8 * a))⌋₊,
        ‖f m * (∑ d ∈ Icc 1 ⌊(N : ℝ) / (m : ℝ)⌋₊, lam d -
          ∑ d ∈ Icc 1 ⌊Real.exp (Real.log N / (8 * a))⌋₊, lam d)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Icc 1 ⌊(N : ℝ) / Real.exp (Real.log N / (8 * a))⌋₊,
        Q * ((N : ℝ) * (1 / (m : ℝ)) + Real.exp (Real.log N / (8 * a))) := sum_le_sum hterm
    _ = Q * ((N : ℝ) * ∑ m ∈ Icc 1 ⌊(N : ℝ) / Real.exp (Real.log N / (8 * a))⌋₊, (1 / (m : ℝ)) +
          (⌊(N : ℝ) / Real.exp (Real.log N / (8 * a))⌋₊ : ℝ) *
            Real.exp (Real.log N / (8 * a))) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        simp
    _ ≤ Q * ((N : ℝ) * (1 + Real.log N) + N) := by
        gcongr
        linarith
    _ = M0 * (8 * a) ^ (a + 1) * (N * Real.log N ^ (-a)) * ((Real.log N + 2) / Real.log N) := by
        rw [hQ]; field_simp; ring

/-- The Abel remainder. -/
lemma boundR {a M : ℝ} (ha : 1 ≤ a) (hM : 1 ≤ M) (f : ℕ → ℂ) (N : ℕ) (hN : 2 ≤ N)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (IH : ∀ k : ℕ, 2 ≤ k → k < N → ‖∑ n ∈ Icc 1 k, f n‖ ≤ M * (k * Real.log k ^ (-a))) :
    ‖∑ k ∈ Ico 1 N, (∑ n ∈ Icc 1 k, f n) *
        ((Real.log ((k : ℝ) + 1) - Real.log k : ℝ) : ℂ)‖ ≤ M * (K a * (N * Real.log N ^ (-a))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2a : 1 ≤ Real.log 2 ^ (-a) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl2 (by linarith [Real.log_two_lt_d9]) (by linarith)
  rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < N)]
  have h1 : ‖(∑ n ∈ Icc 1 1, f n) * ((Real.log (((1 : ℕ) : ℝ) + 1) - Real.log ((1 : ℕ) : ℝ) : ℝ) : ℂ)‖
      ≤ M * Real.log 2 ^ (-a) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    rw [abs_of_pos hl2]
    calc ‖f 1‖ * Real.log 2 ≤ 1 * 1 := by
          apply mul_le_mul (hf 1) (by linarith [Real.log_two_lt_d9]) hl2.le zero_le_one
      _ ≤ M * Real.log 2 ^ (-a) := by nlinarith
  have hk : ∀ k ∈ Ico (1 + 1) N, ‖(∑ n ∈ Icc 1 k, f n) *
      ((Real.log ((k : ℝ) + 1) - Real.log k : ℝ) : ℂ)‖ ≤ M * Real.log k ^ (-a) := by
    intro k hk
    rw [mem_Ico] at hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hkpos : (0 : ℝ) < k := by linarith
    have hdiff0 : 0 ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
      have := Real.log_le_log hkpos (by linarith : (k : ℝ) ≤ k + 1); linarith
    have hdiff : Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 / k := by
      rw [← Real.log_div (by linarith) hkpos.ne']
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) / k)
      have e : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff0]
    have hS := IH k hk.1 hk.2
    have hla : 0 ≤ Real.log k ^ (-a) := by positivity
    calc ‖∑ n ∈ Icc 1 k, f n‖ * (Real.log ((k : ℝ) + 1) - Real.log k)
        ≤ (M * (k * Real.log k ^ (-a))) * (1 / k) :=
          mul_le_mul hS hdiff hdiff0 (by positivity)
      _ = M * Real.log k ^ (-a) := by field_simp
  have hsb := sum_bound ha N hN
  calc ‖(∑ n ∈ Icc 1 1, f n) * ((Real.log (((1 : ℕ) : ℝ) + 1) - Real.log ((1 : ℕ) : ℝ) : ℝ) : ℂ) +
        ∑ k ∈ Ico (1 + 1) N, (∑ n ∈ Icc 1 k, f n) *
          ((Real.log ((k : ℝ) + 1) - Real.log k : ℝ) : ℂ)‖
      ≤ ‖(∑ n ∈ Icc 1 1, f n) * ((Real.log (((1 : ℕ) : ℝ) + 1) - Real.log ((1 : ℕ) : ℝ) : ℝ) : ℂ)‖ +
        ∑ k ∈ Ico (1 + 1) N, ‖(∑ n ∈ Icc 1 k, f n) *
          ((Real.log ((k : ℝ) + 1) - Real.log k : ℝ) : ℂ)‖ :=
        le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ M * Real.log 2 ^ (-a) + ∑ k ∈ Ico (1 + 1) N, M * Real.log k ^ (-a) :=
        add_le_add h1 (sum_le_sum hk)
    _ = M * (Real.log 2 ^ (-a) + ∑ k ∈ Ico 2 N, Real.log k ^ (-a)) := by
        rw [mul_add, mul_sum]
    _ ≤ M * (K a * (N * Real.log N ^ (-a))) := by gcongr

/-- The contraction (real arithmetic only). -/
lemma combine {a L M M0 Cm Kc P W s A B R : ℝ} (ha : 1 ≤ a) (hCm : 0 ≤ Cm) (hKc : 0 ≤ Kc)
    (hL : 8 * (a + 3 * Cm + Kc) ≤ L) (hM0 : 0 ≤ M0) (hP : 0 ≤ P) (hMP : 6 * P * M0 ≤ M)
    (hW : 0 < W) (hM : 0 ≤ M)
    (hs : s * L ≤ A + B + R)
    (hA : A ≤ 16 / 7 * M * W * (L / (8 * a) + Cm))
    (hB : B ≤ M0 * P * W * ((L + 2) / L))
    (hR : R ≤ M * (Kc * W)) :
    s ≤ M * W := by
  have ha0 : 0 < a := by linarith
  have hL8 : 8 ≤ L := by nlinarith
  have hLpos : 0 < L := by linarith
  have hMW : 0 ≤ M * W := mul_nonneg hM hW.le
  have hA' : A ≤ 2 / 7 * (M * W * L) + 16 / 7 * M * W * Cm := by
    have h8 : L / (8 * a) ≤ L / 8 :=
      div_le_div_of_nonneg_left hLpos.le (by norm_num) (by linarith)
    calc A ≤ 16 / 7 * M * W * (L / (8 * a) + Cm) := hA
      _ ≤ 16 / 7 * M * W * (L / 8 + Cm) := by gcongr
      _ = 2 / 7 * (M * W * L) + 16 / 7 * M * W * Cm := by ring
  have hB' : B ≤ M * W * L / 24 := by
    have h1 : (L + 2) / L ≤ 2 := by rw [div_le_iff₀ hLpos]; linarith
    have h2 : M0 * P ≤ M / 6 := by linarith
    calc B ≤ M0 * P * W * ((L + 2) / L) := hB
      _ ≤ (M / 6) * W * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h2 hW.le) h1 (by positivity)
          positivity
      _ = M * W / 3 := by ring
      _ ≤ M * W * L / 24 := by nlinarith
  have hC : 16 / 7 * Cm + Kc ≤ L / 8 := by linarith
  have hfin : s * L ≤ M * W * L := by
    nlinarith [mul_le_mul_of_nonneg_left hC hMW]
  exact le_of_mul_le_mul_right hfin hLpos

theorem meanFromLam (hH : SqTwistPlan.Hyperbola) (hM : SqTwistPlan.MertensLam) :
    SqTwistPlan.MeanFromLam := by
  intro a ha
  obtain ⟨Cm, hCm0, hCm⟩ := hM
  have ha0 : 0 < a := by linarith
  have hK0 : 0 ≤ K a := by unfold K; positivity
  have hP1 : 1 ≤ (8 * a) ^ (a + 1) := Real.one_le_rpow (by linarith) (by linarith)
  have hL8 : 8 * a ≤ 8 * (a + 3 * Cm + K a) := by nlinarith
  refine ⟨max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)), ?_⟩
  intro f lam M0 hM0 hf hlam hconv hpsi
  have hCa0 : 0 ≤ max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) :=
    le_trans (by positivity) (le_max_right _ _)
  have hL0a : (8 * (a + 3 * Cm + K a)) ^ a ≤
      max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) * M0 := by
    calc (8 * (a + 3 * Cm + K a)) ^ a ≤ max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) :=
          le_max_left _ _
      _ ≤ max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) * M0 := by nlinarith
  have hMP : 6 * (8 * a) ^ (a + 1) * M0 ≤
      max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) * M0 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hM1 : 1 ≤ max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) * M0 := by
    nlinarith
  have hMnn : 0 ≤ max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) * M0 := by linarith
  -- the integer claim, by strong induction
  have key : ∀ N : ℕ, 2 ≤ N → ‖∑ n ∈ Icc 1 N, f n‖ ≤
      max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) * M0 *
        (N * Real.log N ^ (-a)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    by_cases hsmall : Real.log N ≤ 8 * (a + 3 * Cm + K a)
    · exact le_trans (norm_sum_le_N f hf N) (triv_le ha0.le (by linarith) hsmall hL0a)
    · push Not at hsmall
      have hLpos : 0 < Real.log N := by linarith
      have IH : ∀ k : ℕ, 2 ≤ k → k < N → ‖∑ n ∈ Icc 1 k, f n‖ ≤
          max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) * M0 *
            (k * Real.log k ^ (-a)) :=
        fun k hk hkN => ih k hkN hk
      have hLa : 8 * a ≤ Real.log N := by linarith
      have habel := abel_log f N (by omega)
      have hconvsum : ∑ n ∈ Icc 1 N, f n * ((Real.log n : ℝ) : ℂ) =
          ∑ n ∈ Icc 1 N, ∑ z ∈ n.divisorsAntidiagonal, lam z.1 * f z.2 :=
        sum_congr rfl (fun n hn => hconv n (mem_Icc.mp hn).1)
      have hhyp := hH lam f (N : ℝ) (Real.exp (Real.log N / (8 * a))) (Real.exp_pos _)
      rw [Nat.floor_natCast] at hhyp
      rw [hconvsum, hhyp] at habel
      have hA := boundA ha hMnn lam f N hlam hCm hLa IH
      have hB := boundB ha (by linarith) lam f N hf hpsi hLa
      have hR := boundR ha hM1 f N hN hf IH
      have hW : 0 < (N : ℝ) * Real.log N ^ (-a) := by positivity
      refine combine ha hCm0 hK0 hsmall.le (by linarith) (by linarith) hMP hW hMnn ?_ hA hB hR
      calc ‖∑ n ∈ Icc 1 N, f n‖ * Real.log N
          = ‖(∑ n ∈ Icc 1 N, f n) * ((Real.log N : ℝ) : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hLpos.le]
        _ = ‖_ + _ + _‖ := by rw [habel]
        _ ≤ _ := norm_add₃_le
  -- real `Y`
  intro Y hY
  have hY1 : 1 < Y := by linarith
  have hNY : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hYN : Y < ⌊Y⌋₊ + 1 := Nat.lt_floor_add_one Y
  by_cases hsmall : Real.log Y ≤ 8 * (a + 3 * Cm + K a)
  · calc ‖∑ n ∈ Icc 1 ⌊Y⌋₊, f n‖ ≤ ⌊Y⌋₊ := norm_sum_le_N f hf _
      _ ≤ Y := hNY
      _ ≤ max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) * M0 *
            (Y * Real.log Y ^ (-a)) := triv_le ha0.le hY1 hsmall hL0a
      _ = _ := by ring
  · push Not at hsmall
    have hYbig : Real.exp (8 * a) ≤ Y := by
      have h1 : Real.exp (8 * (a + 3 * Cm + K a)) < Y := by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < Y)]
        exact Real.exp_lt_exp.mpr hsmall
      linarith [Real.exp_le_exp.mpr hL8]
    have hNa : Real.exp a ≤ ⌊Y⌋₊ := by
      have h1 : Real.exp a + 1 ≤ Real.exp (8 * a) := by
        have e : Real.exp (8 * a) = Real.exp a * Real.exp (7 * a) := by
          rw [← Real.exp_add]; ring_nf
        have h7 : 1 + 7 * a ≤ Real.exp (7 * a) := by linarith [Real.add_one_le_exp (7 * a)]
        have hea : 1 ≤ Real.exp a := Real.one_le_exp ha0.le
        nlinarith
      linarith
    have hN2 : 2 ≤ ⌊Y⌋₊ := by
      have : (2 : ℝ) ≤ ⌊Y⌋₊ := by linarith [Real.add_one_le_exp a]
      exact_mod_cast this
    calc ‖∑ n ∈ Icc 1 ⌊Y⌋₊, f n‖
        ≤ max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) * M0 *
            (⌊Y⌋₊ * Real.log ⌊Y⌋₊ ^ (-a)) := key _ hN2
      _ ≤ max ((8 * (a + 3 * Cm + K a)) ^ a) (6 * (8 * a) ^ (a + 1)) * M0 *
            (Y * Real.log Y ^ (-a)) := by
          exact mul_le_mul_of_nonneg_left (mono_phi ha0 hNa hNY) hMnn
      _ = _ := by ring

end Opus1393
