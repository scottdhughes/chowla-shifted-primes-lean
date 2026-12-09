import TitchPlan

/-! unit, node n22 (`TitchPlan.LogSum`), work in progress: the derivative-free route of the note on n22.
Lemmas (1)-(3): log increments, geometric-sum bounds, and the increment bound for `a(M)`. -/

namespace T1326Log

open Finset

/-- (2) For `0 ≤ v ≤ u`: `v^j (u−v)(j+1) ≤ u^{j+1} − v^{j+1} ≤ u^j (u−v)(j+1)`. -/
lemma pow_succ_sub_bounds (u v : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) (j : ℕ) :
    v ^ j * (u - v) * ((j : ℝ) + 1) ≤ u ^ (j + 1) - v ^ (j + 1) ∧
      u ^ (j + 1) - v ^ (j + 1) ≤ u ^ j * (u - v) * ((j : ℝ) + 1) := by
  have hg := geom_sum₂_mul u v (j + 1)
  have e : ∀ i, j + 1 - 1 - i = j - i := fun i => by omega
  simp only [e] at hg
  rw [← hg]
  have hu : 0 ≤ u := le_trans hv hvu
  have hterm : ∀ i ∈ range (j + 1), v ^ j ≤ u ^ i * v ^ (j - i) ∧ u ^ i * v ^ (j - i) ≤ u ^ j := by
    intro i hi
    have hij : i ≤ j := by simp at hi; omega
    constructor
    · calc v ^ j = v ^ i * v ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
        _ ≤ u ^ i * v ^ (j - i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hvu i) (pow_nonneg hv _)
    · calc u ^ i * v ^ (j - i) ≤ u ^ i * u ^ (j - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvu _) (pow_nonneg hu _)
        _ = u ^ j := by rw [← pow_add, Nat.add_sub_cancel' hij]
  set S := ∑ i ∈ range (j + 1), u ^ i * v ^ (j - i) with hS
  have hs1 : ∑ i ∈ range (j + 1), v ^ j ≤ S := sum_le_sum fun i hi => (hterm i hi).1
  have hs2 : S ≤ ∑ i ∈ range (j + 1), u ^ j := sum_le_sum fun i hi => (hterm i hi).2
  rw [sum_const, card_range, nsmul_eq_mul] at hs1 hs2
  push_cast at hs1 hs2
  have hd : 0 ≤ u - v := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hs1 hd]
  · nlinarith [mul_le_mul_of_nonneg_right hs2 hd]

/-- (1) For real `m ≥ 2`: `1/m ≤ log m − log (m−1) ≤ 1/(m−1)`. -/
lemma log_diff_bounds (m : ℝ) (hm : 2 ≤ m) :
    1 / m ≤ Real.log m - Real.log (m - 1) ∧ Real.log m - Real.log (m - 1) ≤ 1 / (m - 1) := by
  have hm1 : 0 < m - 1 := by linarith
  have hm0 : 0 < m := by linarith
  have hm0' : m ≠ 0 := hm0.ne'
  have hm1' : m - 1 ≠ 0 := hm1.ne'
  rw [← Real.log_div hm0' hm1']
  have hx : 0 < m / (m - 1) := div_pos hm0 hm1
  constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos hx
    have e : 1 - (m / (m - 1))⁻¹ = 1 / m := by field_simp; ring
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hx
    have e : m / (m - 1) - 1 = 1 / (m - 1) := by field_simp; ring
    linarith

/-- (3) For real `m ≥ 2`, `u = log m`, `v = log (m−1)`:
`|u^j/m − (u^{j+1}/(j+1) − v^{j+1}/(j+1))| ≤ (j+1)(1+u)^j/(m(m−1))`. -/
lemma incr_bound (j : ℕ) (m : ℝ) (hm : 2 ≤ m) :
    |Real.log m ^ j / m - (Real.log m ^ (j + 1) / ((j : ℝ) + 1) -
        Real.log (m - 1) ^ (j + 1) / ((j : ℝ) + 1))| ≤
      ((j : ℝ) + 1) * (1 + Real.log m) ^ j / (m * (m - 1)) := by
  obtain ⟨hδ1, hδ2⟩ := log_diff_bounds m hm
  set u := Real.log m with hu
  set v := Real.log (m - 1) with hv
  have hm1 : 1 ≤ m - 1 := by linarith
  have hv0 : 0 ≤ v := Real.log_nonneg hm1
  have hvu : v ≤ u := Real.log_le_log (by linarith) (by linarith)
  have hu0 : 0 ≤ u := le_trans hv0 hvu
  obtain ⟨hp1, hp2⟩ := pow_succ_sub_bounds u v hv0 hvu j
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hFd' : u ^ (j + 1) / ((j : ℝ) + 1) - v ^ (j + 1) / ((j : ℝ) + 1) =
      (u ^ (j + 1) - v ^ (j + 1)) / ((j : ℝ) + 1) := by ring
  rw [hFd']
  set Fd := (u ^ (j + 1) - v ^ (j + 1)) / ((j : ℝ) + 1) with hFd
  have hFlo : v ^ j * (u - v) ≤ Fd := by rw [hFd, le_div_iff₀ hj1]; linarith
  have hFhi : Fd ≤ u ^ j * (u - v) := by rw [hFd, div_le_iff₀ hj1]; linarith
  have hdiff : u ^ j - v ^ j ≤ (j : ℝ) * (1 + u) ^ j * (u - v) := by
    cases j with
    | zero => simp
    | succ j' =>
      obtain ⟨_, h2⟩ := pow_succ_sub_bounds u v hv0 hvu j'
      have h3 : u ^ j' ≤ (1 + u) ^ (j' + 1) := by
        calc u ^ j' ≤ (1 + u) ^ j' := pow_le_pow_left₀ hu0 (by linarith) j'
          _ ≤ (1 + u) ^ (j' + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ j')
      have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ u - v)
      have h5 : (0 : ℝ) ≤ (j' : ℝ) + 1 := by positivity
      have h6 := mul_le_mul_of_nonneg_right h4 h5
      push_cast
      nlinarith
  have hm0 : 0 < m := by linarith
  have hmm : 0 < m * (m - 1) := by positivity
  have hid : 1 / (m - 1) - 1 / m = 1 / (m * (m - 1)) := by
    field_simp; ring
  have huj : u ^ j ≤ (1 + u) ^ j := pow_le_pow_left₀ hu0 (by linarith) j
  have hW0 : 0 ≤ (1 + u) ^ j := pow_nonneg (by linarith) j
  rw [abs_le]
  constructor
  · have L3 : u - v - 1 / m ≤ 1 / (m * (m - 1)) := by linarith
    have L4 : u ^ j * (u - v - 1 / m) ≤ u ^ j * (1 / (m * (m - 1))) :=
      mul_le_mul_of_nonneg_left L3 (pow_nonneg hu0 j)
    have L5 : u ^ j * (1 / (m * (m - 1))) ≤ ((j : ℝ) + 1) * (1 + u) ^ j / (m * (m - 1)) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ hmm.le
      have : (1 + u) ^ j ≤ ((j : ℝ) + 1) * (1 + u) ^ j := by
        have : (1 : ℝ) ≤ (j : ℝ) + 1 := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
        nlinarith
      linarith
    have L2 : u ^ j / m - u ^ j * (u - v) = -(u ^ j * (u - v - 1 / m)) := by ring
    have L1 : u ^ j / m - u ^ j * (u - v) ≤ u ^ j / m - Fd := by linarith
    have : -(((j : ℝ) + 1) * (1 + u) ^ j / (m * (m - 1))) ≤ -(u ^ j * (u - v - 1 / m)) := by linarith
    linarith
  · have U2 : v ^ j * (1 / m) ≤ v ^ j * (u - v) := mul_le_mul_of_nonneg_left hδ1 (pow_nonneg hv0 j)
    have U3 : u ^ j / m - v ^ j * (1 / m) = (u ^ j - v ^ j) / m := by ring
    have U4 : (u ^ j - v ^ j) / m ≤ (j : ℝ) * (1 + u) ^ j * (u - v) / m :=
      div_le_div_of_nonneg_right hdiff hm0.le
    have U5 : (j : ℝ) * (1 + u) ^ j * (u - v) / m ≤ (j : ℝ) * (1 + u) ^ j * (1 / (m - 1)) / m := by
      apply div_le_div_of_nonneg_right _ hm0.le
      exact mul_le_mul_of_nonneg_left hδ2 (mul_nonneg (Nat.cast_nonneg j) hW0)
    have U6 : (j : ℝ) * (1 + u) ^ j * (1 / (m - 1)) / m ≤ ((j : ℝ) + 1) * (1 + u) ^ j / (m * (m - 1)) := by
      have e : (j : ℝ) * (1 + u) ^ j * (1 / (m - 1)) / m = (j : ℝ) * (1 + u) ^ j / (m * (m - 1)) := by
        field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ hmm.le
      nlinarith
    linarith

lemma key_ab (j : ℕ) (m a b : ℝ) (hm : 2 ≤ m) (hA2 : (j : ℝ) * 2 ^ j + 2 ≤ a) (hab : a ≤ b)
    (hb2 : b ≤ 2 * a) (hδ : (m - 1) * (b - a) ≤ 1) : a ^ j / 2 ≤ m * a ^ j - (m - 1) * b ^ j := by
  have hm10 : 0 < m - 1 := by linarith
  have ha0 : 0 ≤ a := by have : (0 : ℝ) ≤ (j : ℝ) * 2 ^ j := by positivity
                         linarith
  cases j with
  | zero => simp only [pow_zero]; linarith
  | succ j' =>
    obtain ⟨_, h2⟩ := pow_succ_sub_bounds b a ha0 hab j'
    have hbj : b ^ j' ≤ 2 ^ j' * a ^ j' := by
      calc b ^ j' ≤ (2 * a) ^ j' := pow_le_pow_left₀ (by linarith) hb2 j'
        _ = 2 ^ j' * a ^ j' := mul_pow 2 a j'
    have h3 : (m - 1) * (b ^ (j' + 1) - a ^ (j' + 1)) ≤ ((j' : ℝ) + 1) * 2 ^ j' * a ^ j' := by
      calc (m - 1) * (b ^ (j' + 1) - a ^ (j' + 1)) ≤ (m - 1) * (b ^ j' * (b - a) * ((j' : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h2 hm10.le
        _ = ((m - 1) * (b - a)) * (b ^ j' * ((j' : ℝ) + 1)) := by ring
        _ ≤ 1 * (b ^ j' * ((j' : ℝ) + 1)) := by
            apply mul_le_mul_of_nonneg_right hδ
            exact mul_nonneg (pow_nonneg (by linarith) _) (by positivity)
        _ ≤ 2 ^ j' * a ^ j' * ((j' : ℝ) + 1) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hbj (by positivity)
        _ = ((j' : ℝ) + 1) * 2 ^ j' * a ^ j' := by ring
    have hA' : ((j' : ℝ) + 1) * 2 ^ (j' + 1) ≤ a := by
      have := hA2; push_cast at this; linarith
    have haj : 0 ≤ a ^ j' := pow_nonneg ha0 j'
    have h5 : ((j' : ℝ) + 1) * 2 ^ (j' + 1) * a ^ j' ≤ a * a ^ j' := mul_le_mul_of_nonneg_right hA' haj
    have h4 : ((j' : ℝ) + 1) * 2 ^ j' * a ^ j' ≤ a ^ (j' + 1) / 2 := by
      rw [pow_succ a j', pow_succ (2 : ℝ) j'] at *
      nlinarith
    nlinarith

/-- (4) Telescoping majorant: for real `m ≥ 2` and `A = j 2^j + 2`,
`(1 + log m)^j/(m(m−1)) ≤ 2 ((A + log (m−1))^j/(m−1) − (A + log m)^j/m)`. -/
lemma tele_bound (j : ℕ) (m : ℝ) (hm : 2 ≤ m) :
    (1 + Real.log m) ^ j / (m * (m - 1)) ≤
      2 * (((j : ℝ) * 2 ^ j + 2 + Real.log (m - 1)) ^ j / (m - 1) -
        ((j : ℝ) * 2 ^ j + 2 + Real.log m) ^ j / m) := by
  obtain ⟨hδ1, hδ2⟩ := log_diff_bounds m hm
  have hm1 : 1 ≤ m - 1 := by linarith
  have hv0 : 0 ≤ Real.log (m - 1) := Real.log_nonneg hm1
  have hvu : Real.log (m - 1) ≤ Real.log m := Real.log_le_log (by linarith) (by linarith)
  have hu0 : 0 ≤ Real.log m := le_trans hv0 hvu
  have hm0 : 0 < m := by linarith
  have hm10 : 0 < m - 1 := by linarith
  have hm0' : m ≠ 0 := hm0.ne'
  have hm10' : m - 1 ≠ 0 := hm10.ne'
  have hmm : 0 < m * (m - 1) := by positivity
  have hjp : (0 : ℝ) ≤ (j : ℝ) * 2 ^ j := by positivity
  have hd1 : Real.log m - Real.log (m - 1) ≤ 1 := by
    have : 1 / (m - 1) ≤ 1 := by rw [div_le_one hm10]; exact hm1
    linarith
  have hδ : (m - 1) * (((j : ℝ) * 2 ^ j + 2 + Real.log m) - ((j : ℝ) * 2 ^ j + 2 + Real.log (m - 1))) ≤ 1 := by
    have e : ((j : ℝ) * 2 ^ j + 2 + Real.log m) - ((j : ℝ) * 2 ^ j + 2 + Real.log (m - 1)) =
        Real.log m - Real.log (m - 1) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hδ2 hm10.le
    rwa [mul_one_div_cancel hm10'] at this
  have hkey := key_ab j m ((j : ℝ) * 2 ^ j + 2 + Real.log (m - 1)) ((j : ℝ) * 2 ^ j + 2 + Real.log m) hm
    (by linarith) (by linarith) (by linarith) hδ
  have hW : (1 + Real.log m) ^ j ≤ ((j : ℝ) * 2 ^ j + 2 + Real.log (m - 1)) ^ j :=
    pow_le_pow_left₀ (by linarith) (by linarith) j
  have e : 2 * (((j : ℝ) * 2 ^ j + 2 + Real.log (m - 1)) ^ j / (m - 1) -
        ((j : ℝ) * 2 ^ j + 2 + Real.log m) ^ j / m) =
      2 * (m * ((j : ℝ) * 2 ^ j + 2 + Real.log (m - 1)) ^ j -
        (m - 1) * ((j : ℝ) * 2 ^ j + 2 + Real.log m) ^ j) / (m * (m - 1)) := by
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ hmm.le
  linarith

set_option maxHeartbeats 1000000 in
/-- Node n22: `TitchPlan.LogSum`. -/
theorem logSum : TitchPlan.LogSum := by
  intro j
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (j : ℝ) * 2 ^ j + 2 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have : (0 : ℝ) ≤ (j : ℝ) * 2 ^ j := by positivity
    rw [hA]; linarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ M, a M = ∑ b ∈ Icc 1 M, Real.log b ^ j / b -
      Real.log M ^ (j + 1) / ((j : ℝ) + 1) := ⟨_, fun M => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, ∀ M, h M = (A + Real.log M) ^ j / M := ⟨_, fun M => rfl⟩
  have hh0 : ∀ M, 0 ≤ h M := by
    intro M; rw [hh]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    · have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have : 0 ≤ A + Real.log M := by have := Real.log_nonneg h1; linarith
      positivity
  have hj0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hincr : ∀ M : ℕ, 1 ≤ M → |a (M + 1) - a M| ≤ 2 * ((j : ℝ) + 1) * (h M - h (M + 1)) := by
    intro M hM
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hm : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 := incr_bound j ((M + 1 : ℕ) : ℝ) hm
    have h2 := tele_bound j ((M + 1 : ℕ) : ℝ) hm
    have hsub : ((M + 1 : ℕ) : ℝ) - 1 = (M : ℝ) := by push_cast; ring
    rw [hsub] at h1 h2
    rw [← hA] at h2
    have hdiff : a (M + 1) - a M = Real.log ((M + 1 : ℕ) : ℝ) ^ j / ((M + 1 : ℕ) : ℝ) -
        (Real.log ((M + 1 : ℕ) : ℝ) ^ (j + 1) / ((j : ℝ) + 1) -
          Real.log (M : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) := by
      rw [ha, ha, Finset.sum_Icc_succ_top (by omega)]
      ring
    rw [hdiff, hh, hh]
    calc _ ≤ ((j : ℝ) + 1) * (1 + Real.log ((M + 1 : ℕ) : ℝ)) ^ j / (((M + 1 : ℕ) : ℝ) * (M : ℝ)) := h1
      _ = ((j : ℝ) + 1) * ((1 + Real.log ((M + 1 : ℕ) : ℝ)) ^ j / (((M + 1 : ℕ) : ℝ) * (M : ℝ))) := by
          ring
      _ ≤ ((j : ℝ) + 1) * (2 * ((A + Real.log (M : ℝ)) ^ j / (M : ℝ) -
            (A + Real.log ((M + 1 : ℕ) : ℝ)) ^ j / ((M + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hj0
      _ = 2 * ((j : ℝ) + 1) * ((A + Real.log (M : ℝ)) ^ j / (M : ℝ) -
            (A + Real.log ((M + 1 : ℕ) : ℝ)) ^ j / ((M + 1 : ℕ) : ℝ)) := by ring
  -- partial sums of the tail from `M`
  have hpart : ∀ M : ℕ, 1 ≤ M → ∀ N : ℕ,
      ∑ n ∈ range N, |a (M + (n + 1)) - a (M + n)| ≤ 2 * ((j : ℝ) + 1) * h M := by
    intro M hM N
    have hle : ∑ n ∈ range N, |a (M + (n + 1)) - a (M + n)| ≤
        ∑ n ∈ range N, 2 * ((j : ℝ) + 1) * (h (M + n) - h (M + (n + 1))) := by
      apply sum_le_sum
      intro n _
      have := hincr (M + n) (by omega)
      rwa [add_assoc] at this
    rw [← mul_sum, sum_range_sub' (fun n => h (M + n)) N] at hle
    simp only [add_zero] at hle
    have := hh0 (M + N)
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ n, s n = a (1 + (n + 1)) - a (1 + n) := ⟨_, fun n => rfl⟩
  have hsabs : Summable (fun n => |s n|) := by
    apply summable_of_sum_range_le (c := 2 * ((j : ℝ) + 1) * h 1) (fun n => abs_nonneg _)
    intro N
    simp only [hs]
    exact hpart 1 le_rfl N
  have hsum : Summable s := by
    apply Summable.of_norm
    simpa [Real.norm_eq_abs] using hsabs
  -- the tail bound
  have htail : ∀ M : ℕ, 1 ≤ M → |a M - (a 1 + ∑' n, s n)| ≤ 2 * ((j : ℝ) + 1) * h M := by
    intro M hM
    have hsplit := Summable.sum_add_tsum_nat_add (M - 1) hsum
    have htele : ∑ i ∈ range (M - 1), s i = a M - a 1 := by
      simp only [hs]
      rw [sum_range_sub (fun i => a (1 + i)) (M - 1)]
      simp only [add_zero]
      congr 2
      omega
    have hshift : ∀ n, s (n + (M - 1)) = a (M + (n + 1)) - a (M + n) := by
      intro n
      rw [hs]
      have e1 : 1 + (n + (M - 1) + 1) = M + (n + 1) := by omega
      have e2 : 1 + (n + (M - 1)) = M + n := by omega
      rw [e1, e2]
    have hval : a M - (a 1 + ∑' n, s n) = -∑' n, s (n + (M - 1)) := by
      rw [← hsplit, htele]; ring
    rw [hval, abs_neg]
    have hsum' : Summable (fun n => |s (n + (M - 1))|) :=
      (summable_nat_add_iff (M - 1)).mpr hsabs
    calc |∑' n, s (n + (M - 1))| ≤ ∑' n, |s (n + (M - 1))| := by
          have := norm_tsum_le_tsum_norm (f := fun n => s (n + (M - 1)))
            (by simpa [Real.norm_eq_abs] using hsum')
          simpa [Real.norm_eq_abs] using this
      _ ≤ 2 * ((j : ℝ) + 1) * h M := by
          apply Real.tsum_le_of_sum_range_le (fun n => abs_nonneg _)
          intro N
          simp only [hshift]
          exact hpart M hM N
  refine ⟨a 1 + ∑' n, s n, 4 * ((j : ℝ) + 1) * A ^ j + 2, ?_⟩
  intro V hV
  have hM1 : 1 ≤ ⌊V⌋₊ := Nat.le_floor (by exact_mod_cast hV)
  set M := ⌊V⌋₊ with hMdef
  have hMV : (M : ℝ) ≤ V := Nat.floor_le (by linarith)
  have hVM : V < (M : ℝ) + 1 := Nat.lt_floor_add_one V
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < M := by linarith
  have hV0 : 0 < V := by linarith
  have hV2 : V ≤ 2 * M := by linarith
  have h2M : 1 / (M : ℝ) ≤ 2 / V := by
    rw [div_le_div_iff₀ hMpos hV0]; linarith
  have hT := htail M hM1
  have hsplit : ∑ b ∈ Icc 1 M, Real.log b ^ j / b - Real.log V ^ (j + 1) / ((j : ℝ) + 1) -
      (a 1 + ∑' n, s n) = (a M - (a 1 + ∑' n, s n)) +
        (Real.log M ^ (j + 1) / ((j : ℝ) + 1) - Real.log V ^ (j + 1) / ((j : ℝ) + 1)) := by
    rw [ha M]; ring
  rw [hsplit]
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1r
  have hlogMV : Real.log M ≤ Real.log V := Real.log_le_log hMpos hMV
  have hlogV0 : 0 ≤ Real.log V := le_trans hlogM0 hlogMV
  obtain ⟨hp1, hp2⟩ := pow_succ_sub_bounds (Real.log V) (Real.log M) hlogM0 hlogMV j
  have hlogdiff : Real.log V - Real.log M ≤ 1 / M := by
    rw [← Real.log_div hV0.ne' hMpos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hV0 hMpos)
    have e : V / M - 1 = (V - M) / M := by field_simp
    have h3 : (V - M) / M ≤ 1 / M := div_le_div_of_nonneg_right (by linarith) hMpos.le
    linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hW1 : 1 ≤ 1 + Real.log V := by linarith
  have hVj : Real.log V ^ j ≤ (1 + Real.log V) ^ j := pow_le_pow_left₀ hlogV0 (by linarith) j
  -- F(V) - F(M)
  have hFV : 0 ≤ Real.log V ^ (j + 1) / ((j : ℝ) + 1) - Real.log M ^ (j + 1) / ((j : ℝ) + 1) := by
    rw [← sub_div]; apply div_nonneg _ hj1.le
    have := pow_le_pow_left₀ hlogM0 hlogMV (j + 1); linarith
  have hFV2 : Real.log V ^ (j + 1) / ((j : ℝ) + 1) - Real.log M ^ (j + 1) / ((j : ℝ) + 1) ≤
      2 * (1 + Real.log V) ^ j / V := by
    rw [← sub_div, div_le_iff₀ hj1]
    have h4 : Real.log V ^ j * (Real.log V - Real.log M) ≤ (1 + Real.log V) ^ j * (2 / V) := by
      apply mul_le_mul hVj (le_trans hlogdiff h2M) (by linarith) (by positivity)
    have h5 : (1 + Real.log V) ^ j * (2 / V) = 2 * (1 + Real.log V) ^ j / V := by ring
    have h6 : 2 * (1 + Real.log V) ^ j / V ≤ 2 * (1 + Real.log V) ^ j / V * ((j : ℝ) + 1) := by
      have : 0 ≤ 2 * (1 + Real.log V) ^ j / V := by positivity
      nlinarith
    nlinarith
  -- h M
  have hhM : 2 * ((j : ℝ) + 1) * h M ≤ 4 * ((j : ℝ) + 1) * A ^ j * (1 + Real.log V) ^ j / V := by
    rw [hh]
    have h7 : A + Real.log M ≤ A * (1 + Real.log V) := by nlinarith
    have h8 : (A + Real.log M) ^ j ≤ A ^ j * (1 + Real.log V) ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h7 j
    have h9 : (A + Real.log M) ^ j / M ≤ A ^ j * (1 + Real.log V) ^ j * (2 / V) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul h8 h2M (by positivity) (by positivity)
    have h10 : 2 * ((j : ℝ) + 1) * ((A + Real.log M) ^ j / M) ≤
        2 * ((j : ℝ) + 1) * (A ^ j * (1 + Real.log V) ^ j * (2 / V)) :=
      mul_le_mul_of_nonneg_left h9 (by positivity)
    have e : 2 * ((j : ℝ) + 1) * (A ^ j * (1 + Real.log V) ^ j * (2 / V)) =
        4 * ((j : ℝ) + 1) * A ^ j * (1 + Real.log V) ^ j / V := by ring
    linarith
  have habs := abs_add_le (a M - (a 1 + ∑' n, s n))
    (Real.log M ^ (j + 1) / ((j : ℝ) + 1) - Real.log V ^ (j + 1) / ((j : ℝ) + 1))
  have hY : |Real.log M ^ (j + 1) / ((j : ℝ) + 1) - Real.log V ^ (j + 1) / ((j : ℝ) + 1)| =
      Real.log V ^ (j + 1) / ((j : ℝ) + 1) - Real.log M ^ (j + 1) / ((j : ℝ) + 1) := by
    rw [abs_sub_comm]; exact abs_of_nonneg hFV
  have efin : (4 * ((j : ℝ) + 1) * A ^ j + 2) * (1 + Real.log V) ^ j / V =
      4 * ((j : ℝ) + 1) * A ^ j * (1 + Real.log V) ^ j / V + 2 * (1 + Real.log V) ^ j / V := by ring
  rw [efin]
  linarith

end T1326Log
