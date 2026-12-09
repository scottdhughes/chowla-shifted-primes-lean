import SqTwistPlan

/-!
# Elementary lemmas for `SqTwistPlan.MeanFromLam` (node n27, (T2)), unit

Namespace `Opus1393` (fresh). Discrete route (n49 blueprint, every step re-derived here):
discrete Abel summation with weight `log` (no integral), the hyperbola cut (`SqTwistPlan.Hyperbola`, n19),
Mertens for `Λ` (`SqTwistPlan.MertensLam`, n20), strong induction on the natural number `N`.
-/

namespace Opus1393

open Finset

/-- The constant of `sum_bound`. -/
noncomputable def K (a : ℝ) : ℝ := 2 ^ a + 2 * (2 * a) ^ a * Real.log 2 ^ (-a)

/-- Trivial bound `|S(N)| ≤ N`. -/
lemma norm_sum_le_N (f : ℕ → ℂ) (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, f n‖ ≤ N := by
  calc ‖∑ n ∈ Icc 1 N, f n‖ ≤ ∑ n ∈ Icc 1 N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) := sum_le_sum (fun n _ => hf n)
    _ = N := by simp

/-- Discrete Abel summation with weight `log`. -/
lemma abel_log (f : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, f n) * ((Real.log N : ℝ) : ℂ) =
      ∑ n ∈ Icc 1 N, f n * ((Real.log n : ℝ) : ℂ) +
      ∑ k ∈ Ico 1 N, (∑ n ∈ Icc 1 k, f n) *
        ((Real.log ((k : ℝ) + 1) - Real.log k : ℝ) : ℂ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Ico_succ_top hN]
    push_cast
    push_cast at ih
    linear_combination ih

/-- `x (log x)^{-a}` is monotone on `[e^a, ∞)`. -/
lemma mono_phi {a x y : ℝ} (ha : 0 < a) (hx : Real.exp a ≤ x) (hxy : x ≤ y) :
    x * Real.log x ^ (-a) ≤ y * Real.log y ^ (-a) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos a) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hu : a ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos a) hx
    rwa [Real.log_exp] at this
  have hv : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hu0 : 0 < Real.log x := lt_of_lt_of_le ha hu
  have hv0 : 0 < Real.log y := lt_of_lt_of_le hu0 hv
  have h1 : Real.log y / Real.log x ≤ Real.exp ((Real.log y - Real.log x) / a) := by
    have h3 : Real.log y / Real.log x ≤ 1 + (Real.log y - Real.log x) / a := by
      rw [div_le_iff₀ hu0]
      have h4 : (Real.log y - Real.log x) ≤ (Real.log y - Real.log x) / a * Real.log x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        nlinarith
      nlinarith
    linarith [Real.add_one_le_exp ((Real.log y - Real.log x) / a)]
  have h2 : (Real.log y / Real.log x) ^ a ≤ Real.exp (Real.log y - Real.log x) := by
    calc (Real.log y / Real.log x) ^ a ≤ (Real.exp ((Real.log y - Real.log x) / a)) ^ a :=
          Real.rpow_le_rpow (by positivity) h1 ha.le
      _ = Real.exp (Real.log y - Real.log x) := by
          rw [← Real.exp_mul]; congr 1; field_simp
  rw [Real.div_rpow hv0.le hu0.le] at h2
  have hua : 0 < Real.log x ^ a := Real.rpow_pos_of_pos hu0 a
  have hva : 0 < Real.log y ^ a := Real.rpow_pos_of_pos hv0 a
  rw [div_le_iff₀ hua] at h2
  rw [Real.rpow_neg hu0.le, Real.rpow_neg hv0.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ hua hva]
  have hxe : Real.exp (Real.log x) = x := Real.exp_log hx0
  have hye : Real.exp (Real.log y) = y := Real.exp_log hy0
  calc x * Real.log y ^ a ≤ x * (Real.exp (Real.log y - Real.log x) * Real.log x ^ a) := by
        gcongr
    _ = y * Real.log x ^ a := by
        rw [Real.exp_sub, hxe, hye]; field_simp

/-- Below the cutoff: `x ≤ M x (log x)^{-a}` when `(log x)^a ≤ L0^a ≤ M`. -/
lemma triv_le {a x L0 M : ℝ} (ha : 0 ≤ a) (hx : 1 < x) (hL : Real.log x ≤ L0) (hM : L0 ^ a ≤ M) :
    x ≤ M * (x * Real.log x ^ (-a)) := by
  have hl : 0 < Real.log x := Real.log_pos hx
  have h1 : Real.log x ^ a ≤ M := le_trans (Real.rpow_le_rpow hl.le hL ha) hM
  have hp : 0 < Real.log x ^ a := Real.rpow_pos_of_pos hl a
  rw [Real.rpow_neg hl.le]
  have hx0 : 0 < x := by linarith
  rw [show M * (x * (Real.log x ^ a)⁻¹) = x * (M / Real.log x ^ a) by ring]
  have : 1 ≤ M / Real.log x ^ a := by rw [le_div_iff₀ hp]; linarith
  nlinarith

/-- Bernoulli: `(1 - 1/(8a))^a ≥ 7/8` for `a ≥ 1`. -/
lemma bernoulli78 {a : ℝ} (ha : 1 ≤ a) : 7 / 8 ≤ (1 - 1 / (8 * a)) ^ a := by
  have ha0 : a ≠ 0 := by positivity
  have hs : -1 ≤ -(1 / (8 * a)) := by
    have : 1 / (8 * a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have h := one_add_mul_self_le_rpow_one_add hs ha
  have e : 1 + a * -(1 / (8 * a)) = 7 / 8 := by field_simp; ring
  rw [e, ← sub_eq_add_neg] at h
  exact h

/-- Harmonic sum: `∑_{m ≤ X} 1/m ≤ 1 + log X` for real `X ≥ 1`. -/
lemma harmonic_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ m ∈ Icc 1 ⌊X⌋₊, (1 / (m : ℝ)) ≤ 1 + Real.log X := by
  have h := harmonic_le_one_add_log ⌊X⌋₊
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hN0 : (0 : ℝ) < ⌊X⌋₊ := by exact_mod_cast hN
  have hlog : Real.log ⌊X⌋₊ ≤ Real.log X := Real.log_le_log hN0 (Nat.floor_le (by linarith))
  simp only [one_div]
  linarith

/-- `L^a ≤ (2a)^a e^{L/2}` for `L ≥ 0`, `a > 0`. -/
lemma pow_le_exp_half {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    L ^ a ≤ (2 * a) ^ a * Real.exp (L / 2) := by
  have h1 : L / (2 * a) ≤ Real.exp (L / (2 * a)) := by
    linarith [Real.add_one_le_exp (L / (2 * a))]
  have h2 : (L / (2 * a)) ^ a ≤ Real.exp (L / 2) := by
    calc (L / (2 * a)) ^ a ≤ (Real.exp (L / (2 * a))) ^ a :=
          Real.rpow_le_rpow (by positivity) h1 ha.le
      _ = Real.exp (L / 2) := by rw [← Real.exp_mul]; congr 1; field_simp
  rw [Real.div_rpow hL (by positivity)] at h2
  have hp : 0 < (2 * a) ^ a := Real.rpow_pos_of_pos (by positivity) a
  rw [div_le_iff₀ hp] at h2
  calc L ^ a ≤ Real.exp (L / 2) * (2 * a) ^ a := h2
    _ = (2 * a) ^ a * Real.exp (L / 2) := mul_comm _ _

/-- The sum of `(log k)^{-a}`, with the extra term `(log 2)^{-a}` that pays for `k = 1`. -/
lemma sum_bound {a : ℝ} (ha : 1 ≤ a) (N : ℕ) (hN : 2 ≤ N) :
    Real.log 2 ^ (-a) + ∑ k ∈ Ico 2 N, Real.log k ^ (-a) ≤
      K a * (N * Real.log N ^ (-a)) := by
  have ha0 : 0 < a := by linarith
  have hN0 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE1 : 1 ≤ Real.exp (Real.log N / 2) := Real.one_le_exp (by positivity)
  have hEE : Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2) = N := by
    rw [← Real.exp_add, add_halves, Real.exp_log (by linarith)]
  rw [← sum_filter_add_sum_filter_not (Ico 2 N) (fun k : ℕ => 2 * Real.log k < Real.log N)]
  -- the small `k`: at most `e^{L/2}` of them, each term at most `(log 2)^{-a}`
  have hcard1 : (((Ico 2 N).filter (fun k : ℕ => 2 * Real.log k < Real.log N)).card : ℝ) ≤
      Real.exp (Real.log N / 2) := by
    have hsub : (Ico 2 N).filter (fun k : ℕ => 2 * Real.log k < Real.log N) ⊆
        Icc 1 ⌊Real.exp (Real.log N / 2)⌋₊ := by
      intro k hk
      rw [mem_filter, mem_Ico] at hk
      rw [mem_Icc]
      refine ⟨by omega, Nat.le_floor ?_⟩
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have : Real.log k < Real.log N / 2 := by linarith [hk.2]
      have := Real.exp_lt_exp.mpr this
      rw [Real.exp_log hk0] at this
      exact this.le
    calc (((Ico 2 N).filter (fun k : ℕ => 2 * Real.log k < Real.log N)).card : ℝ)
        ≤ ((Icc 1 ⌊Real.exp (Real.log N / 2)⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ = ⌊Real.exp (Real.log N / 2)⌋₊ := by simp
      _ ≤ Real.exp (Real.log N / 2) := Nat.floor_le (by positivity)
  have hsmall : ∑ k ∈ (Ico 2 N).filter (fun k : ℕ => 2 * Real.log k < Real.log N),
      Real.log k ^ (-a) ≤ Real.exp (Real.log N / 2) * Real.log 2 ^ (-a) := by
    calc ∑ k ∈ (Ico 2 N).filter (fun k : ℕ => 2 * Real.log k < Real.log N), Real.log k ^ (-a)
        ≤ ∑ k ∈ (Ico 2 N).filter (fun k : ℕ => 2 * Real.log k < Real.log N),
            Real.log 2 ^ (-a) := by
          apply sum_le_sum
          intro k hk
          rw [mem_filter, mem_Ico] at hk
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1.1
          exact Real.rpow_le_rpow_of_nonpos hl2 (Real.log_le_log (by norm_num) hk2) (by linarith)
      _ = (((Ico 2 N).filter (fun k : ℕ => 2 * Real.log k < Real.log N)).card : ℝ) *
            Real.log 2 ^ (-a) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (Real.log N / 2) * Real.log 2 ^ (-a) := by
          gcongr
  -- the large `k`: at most `N` of them, each term at most `(L/2)^{-a} = 2^a L^{-a}`
  have hhalf : (Real.log N / 2) ^ (-a) = 2 ^ a * Real.log N ^ (-a) := by
    rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) a,
      div_inv_eq_mul, mul_comm]
  have hlarge : ∑ k ∈ (Ico 2 N).filter (fun k : ℕ => ¬ 2 * Real.log k < Real.log N),
      Real.log k ^ (-a) ≤ N * (2 ^ a * Real.log N ^ (-a)) := by
    calc ∑ k ∈ (Ico 2 N).filter (fun k : ℕ => ¬ 2 * Real.log k < Real.log N), Real.log k ^ (-a)
        ≤ ∑ k ∈ (Ico 2 N).filter (fun k : ℕ => ¬ 2 * Real.log k < Real.log N),
            (2 ^ a * Real.log N ^ (-a)) := by
          apply sum_le_sum
          intro k hk
          rw [mem_filter] at hk
          have h2 : Real.log N / 2 ≤ Real.log k := by linarith [not_lt.mp hk.2]
          rw [← hhalf]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
      _ = (((Ico 2 N).filter (fun k : ℕ => ¬ 2 * Real.log k < Real.log N)).card : ℝ) *
            (2 ^ a * Real.log N ^ (-a)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ N * (2 ^ a * Real.log N ^ (-a)) := by
          gcongr
          have : ((Ico 2 N).filter (fun k : ℕ => ¬ 2 * Real.log k < Real.log N)).card ≤ N := by
            calc _ ≤ (Ico 2 N).card := card_filter_le _ _
              _ ≤ N := by simp
          exact_mod_cast this
  -- `e^{L/2} ≤ (2a)^a N L^{-a}`
  have hEL : Real.exp (Real.log N / 2) ≤ (2 * a) ^ a * (N * Real.log N ^ (-a)) := by
    have h := pow_le_exp_half ha0 hL.le
    have hLa : 0 < Real.log N ^ a := Real.rpow_pos_of_pos hL a
    rw [Real.rpow_neg hL.le, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hLa]
    calc Real.exp (Real.log N / 2) * Real.log N ^ a
        ≤ Real.exp (Real.log N / 2) * ((2 * a) ^ a * Real.exp (Real.log N / 2)) := by gcongr
      _ = (2 * a) ^ a * (Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2)) := by ring
      _ = (2 * a) ^ a * N := by rw [hEE]
  have hl2a : 1 ≤ Real.log 2 ^ (-a) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl2 (by linarith [Real.log_two_lt_d9]) (by linarith)
  unfold K
  have hp2 : 0 ≤ Real.log 2 ^ (-a) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hEL hp2]

end Opus1393
