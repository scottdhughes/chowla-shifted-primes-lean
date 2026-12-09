import SqEvalPlan

/-!
Proof of `SqEvalPlan.PartialSum` (route step (8)) by discrete summation by parts.

Notation: S = primeSum a, θ = theta a, f(t) = 1 / log t.
1. `sbp`: exact identity for naturals N ≥ M ≥ 2,
 S(N) = θ(N) f(N) + (S(M) - θ(M) f(M)) + Σ_{M ≤ j < N} θ(j) (f(j) - f(j+1)).
2. `theta_bound`: the premise at real t ≥ max(x0, 3) gives |θ(t)| ≤ (|c| + |K|) t.
3. `inv_log_diff`: for 3 ≤ u ≤ v ≤ u + 1, 0 ≤ f(u) - f(v) and u (f(u) - f(v)) ≤ 1 / log² u.
4. `sum_inv_log_sq`: Σ_{M ≤ j < ⌊x⌋} 1 / log² j ≤ 4x / log² x + √x + 1 (split at √x).
5. `partialSum`: assembly, with M = max ⌈x0⌉₊ 3. Eventually (log x)^(7/4-η) ≤ √x
 (Mathlib `isLittleO_log_rpow_rpow_atTop`), so √x ≤ x (log x)^(-7/4+η).
The nonnegativity premise on `a` is not used.
-/

namespace PS1464

open Finset SqEvalPlan

lemma primeSum_floor (a : ℕ → ℝ) (x : ℝ) : primeSum a x = primeSum a (⌊x⌋₊ : ℝ) := by
  unfold primeSum
  rw [Nat.floor_natCast]

lemma theta_floor (a : ℕ → ℝ) (x : ℝ) : theta a x = theta a (⌊x⌋₊ : ℝ) := by
  unfold theta
  rw [Nat.floor_natCast]

lemma primeSum_succ (a : ℕ → ℝ) (n : ℕ) :
    primeSum a ((n + 1 : ℕ) : ℝ) =
      primeSum a (n : ℝ) + (if (n + 1).Prime then a (n + 1) else 0) := by
  unfold primeSum
  rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_Icc_succ_top (by omega)]

lemma theta_succ (a : ℕ → ℝ) (n : ℕ) :
    theta a ((n + 1 : ℕ) : ℝ) =
      theta a (n : ℝ) +
        (if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) * a (n + 1) else 0) := by
  unfold theta
  rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_Icc_succ_top (by omega)]

/-- Exact summation by parts from a base point `M ≥ 2`. -/
lemma sbp (a : ℕ → ℝ) (M : ℕ) (hM : 2 ≤ M) (N : ℕ) (hN : M ≤ N) :
    primeSum a (N : ℝ) =
      theta a (N : ℝ) / Real.log (N : ℝ) +
        (primeSum a (M : ℝ) - theta a (M : ℝ) / Real.log (M : ℝ)) +
        ∑ j ∈ Ico M N,
          theta a (j : ℝ) * (1 / Real.log (j : ℝ) - 1 / Real.log ((j : ℝ) + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [primeSum_succ, theta_succ, Finset.sum_Ico_succ_top hn, ih]
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hM hn
    have hlog : Real.log ((n : ℝ) + 1) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    push_cast
    split_ifs with hp
    · field_simp
      ring
    · ring

lemma one_le_log {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

/-- Crude size bound for θ from the premise. -/
lemma theta_bound (a : ℕ → ℝ) (c η K x0 : ℝ) (hη : η < 1 / 2)
    (h : ∀ x : ℝ, x0 ≤ x →
      |theta a x - c * x * Real.log x ^ (-(1 / 2 : ℝ))| ≤
        K * x * Real.log x ^ (-(3 / 4 : ℝ) + η))
    (t : ℝ) (ht0 : x0 ≤ t) (ht3 : 3 ≤ t) : |theta a t| ≤ (|c| + |K|) * t := by
  have hL : 1 ≤ Real.log t := one_le_log ht3
  have ht : 0 ≤ t := by linarith
  have h1 : Real.log t ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have h1' : 0 ≤ Real.log t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have h2 : Real.log t ^ (-(3 / 4 : ℝ) + η) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have h2' : 0 ≤ Real.log t ^ (-(3 / 4 : ℝ) + η) := Real.rpow_nonneg (by linarith) _
  have hh := h t ht0
  have e1 : |c * t * Real.log t ^ (-(1 / 2 : ℝ))| ≤ |c| * t := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg h1']
    calc |c| * t * Real.log t ^ (-(1 / 2 : ℝ)) ≤ |c| * t * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg c) ht)
      _ = |c| * t := mul_one _
  have e2 : K * t * Real.log t ^ (-(3 / 4 : ℝ) + η) ≤ |K| * t := by
    calc K * t * Real.log t ^ (-(3 / 4 : ℝ) + η)
        ≤ |K| * t * Real.log t ^ (-(3 / 4 : ℝ) + η) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) ht) h2'
      _ ≤ |K| * t * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg K) ht)
      _ = |K| * t := mul_one _
  calc |theta a t|
      = |(theta a t - c * t * Real.log t ^ (-(1 / 2 : ℝ))) +
          c * t * Real.log t ^ (-(1 / 2 : ℝ))| := by rw [sub_add_cancel]
    _ ≤ |theta a t - c * t * Real.log t ^ (-(1 / 2 : ℝ))| +
          |c * t * Real.log t ^ (-(1 / 2 : ℝ))| := abs_add_le _ _
    _ ≤ |K| * t + |c| * t := by linarith
    _ = (|c| + |K|) * t := by ring

/-- Increment of 1/log over a step of length at most 1. -/
lemma inv_log_diff (u v : ℝ) (hu : 3 ≤ u) (huv : u ≤ v) (hv : v ≤ u + 1) :
    0 ≤ 1 / Real.log u - 1 / Real.log v ∧
      u * (1 / Real.log u - 1 / Real.log v) ≤ 1 / Real.log u ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hL : 1 ≤ Real.log u := one_le_log hu
  have hpos : 0 < Real.log u := by linarith
  have hL' : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
  have hpos' : 0 < Real.log v := by linarith
  have hd : u * (Real.log v - Real.log u) ≤ 1 := by
    rw [← Real.log_div hv0.ne' hu0.ne']
    have h1 := Real.log_le_sub_one_of_pos (show 0 < v / u by positivity)
    have e : v / u - 1 = (v - u) / u := by field_simp
    rw [e] at h1
    calc u * Real.log (v / u) ≤ u * ((v - u) / u) := mul_le_mul_of_nonneg_left h1 hu0.le
      _ = v - u := by field_simp
      _ ≤ 1 := by linarith
  have hd0 : 0 ≤ u * (Real.log v - Real.log u) := mul_nonneg hu0.le (by linarith)
  have key : 1 / Real.log u - 1 / Real.log v =
      (Real.log v - Real.log u) / (Real.log u * Real.log v) := by
    rw [div_sub_div _ _ hpos.ne' hpos'.ne']
    ring
  constructor
  · rw [key]
    exact div_nonneg (by linarith) (by positivity)
  · rw [key, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.log u ^ 2 ≤ Real.log u * Real.log v := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (Real.log u))]

/-- Split at √x. -/
lemma sum_inv_log_sq (x : ℝ) (hx : 9 ≤ x) (M : ℕ) (hM : 3 ≤ M) :
    ∑ j ∈ Ico M ⌊x⌋₊, 1 / Real.log (j : ℝ) ^ 2 ≤
      4 * x / Real.log x ^ 2 + (Real.sqrt x + 1) := by
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hpt : ∀ j ∈ Ico M ⌊x⌋₊, 1 / Real.log (j : ℝ) ^ 2 ≤
      4 / Real.log x ^ 2 + (if (j : ℝ) < Real.sqrt x then 1 else 0) := by
    intro j hj
    have hjM : M ≤ j := (Finset.mem_Ico.mp hj).1
    have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast le_trans hM hjM
    have hLj : 1 ≤ Real.log (j : ℝ) := one_le_log hj3
    split_ifs with hlt
    · have e1 : 1 / Real.log (j : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have e2 : 0 ≤ 4 / Real.log x ^ 2 := by positivity
      linarith
    · rw [not_lt] at hlt
      have hlog : Real.log x / 2 ≤ Real.log (j : ℝ) := by
        rw [← Real.log_sqrt hx0.le]
        exact Real.log_le_log hsq hlt
      have h2 : Real.log x ≤ 2 * Real.log (j : ℝ) := by linarith
      rw [add_zero, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_self_le_mul_self hLx.le h2]
  have hcardIco : (((Ico M ⌊x⌋₊).card : ℕ) : ℝ) ≤ x := by
    rw [Nat.card_Ico]
    calc ((⌊x⌋₊ - M : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
      _ ≤ x := Nat.floor_le hx0.le
  have hsub : (Ico M ⌊x⌋₊).filter (fun j : ℕ => (j : ℝ) < Real.sqrt x) ⊆
      range ⌈Real.sqrt x⌉₊ := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    exact Nat.lt_ceil.mpr hj.2
  have hcardF : ((((Ico M ⌊x⌋₊).filter (fun j : ℕ => (j : ℝ) < Real.sqrt x)).card : ℕ) : ℝ)
      ≤ Real.sqrt x + 1 := by
    calc ((((Ico M ⌊x⌋₊).filter (fun j : ℕ => (j : ℝ) < Real.sqrt x)).card : ℕ) : ℝ)
        ≤ (((range ⌈Real.sqrt x⌉₊).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌈Real.sqrt x⌉₊ : ℝ) := by rw [Finset.card_range]
      _ ≤ Real.sqrt x + 1 := (Nat.ceil_lt_add_one hsq.le).le
  calc ∑ j ∈ Ico M ⌊x⌋₊, 1 / Real.log (j : ℝ) ^ 2
      ≤ ∑ j ∈ Ico M ⌊x⌋₊,
          (4 / Real.log x ^ 2 + (if (j : ℝ) < Real.sqrt x then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum hpt
    _ = (((Ico M ⌊x⌋₊).card : ℕ) : ℝ) * (4 / Real.log x ^ 2) +
          ((((Ico M ⌊x⌋₊).filter (fun j : ℕ => (j : ℝ) < Real.sqrt x)).card : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_boole, nsmul_eq_mul]
    _ ≤ x * (4 / Real.log x ^ 2) + (Real.sqrt x + 1) := by
        have h4 : 0 ≤ 4 / Real.log x ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_right hcardIco h4
        linarith
    _ = 4 * x / Real.log x ^ 2 + (Real.sqrt x + 1) := by ring

theorem partialSum : SqEvalPlan.PartialSum := by
  intro a c η K x0 _ha _hη0 hη1 h
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = max ⌈x0⌉₊ 3 := ⟨_, rfl⟩
  have hM3 : 3 ≤ M := by rw [hMdef]; exact le_max_right _ _
  have hMx0 : x0 ≤ (M : ℝ) := by
    rw [hMdef]
    exact le_trans (Nat.le_ceil x0) (by exact_mod_cast le_max_left _ _)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |c| + |K| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨CM, hCM⟩ : ∃ CM : ℝ,
      CM = primeSum a (M : ℝ) - theta a (M : ℝ) / Real.log (M : ℝ) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (7 / 4 - η) (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos)
  refine ⟨|K| + 7 * B + |CM|, max (max ((M : ℝ) + 1) 9) X, ?_⟩
  intro x hx
  have hxM : (M : ℝ) + 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx9 : (9 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxX : X ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hxx0 : x0 ≤ x := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊x⌋₊ := ⟨_, rfl⟩
  have hNM : M ≤ N := by rw [hN]; exact Nat.le_floor (by linarith)
  have hNx : (N : ℝ) ≤ x := by rw [hN]; exact Nat.floor_le hx0.le
  have hxN : x ≤ (N : ℝ) + 1 := by rw [hN]; exact (Nat.lt_floor_add_one x).le
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast le_trans hM3 hNM
  have hNx0 : x0 ≤ (N : ℝ) := le_trans hMx0 (by exact_mod_cast hNM)
  have hL1 : 1 ≤ Real.log x := one_le_log (by linarith)
  have hLpos : 0 < Real.log x := by linarith
  have hps : primeSum a x = primeSum a (N : ℝ) := by rw [hN]; exact primeSum_floor a x
  have hth : theta a x = theta a (N : ℝ) := by rw [hN]; exact theta_floor a x
  have hid := sbp a M (by omega) N hNM
  rw [← hCM] at hid
  have hpow32 : Real.log x ^ (-(3 / 2 : ℝ)) =
      Real.log x ^ (-(1 / 2 : ℝ)) * (Real.log x)⁻¹ := by
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2) + (-1) by norm_num, Real.rpow_add hLpos,
      Real.rpow_neg_one]
  have hpow74 : Real.log x ^ (-(3 / 4 : ℝ) + η) =
      Real.log x ^ (-(7 / 4 : ℝ) + η) * Real.log x := by
    rw [show (-(3 / 4 : ℝ) + η) = (-(7 / 4 : ℝ) + η) + 1 by ring, Real.rpow_add hLpos,
      Real.rpow_one]
  have key : primeSum a x - c * x * Real.log x ^ (-(3 / 2 : ℝ)) =
      (theta a x - c * x * Real.log x ^ (-(1 / 2 : ℝ))) / Real.log x +
        theta a x * (1 / Real.log (N : ℝ) - 1 / Real.log x) + CM +
        ∑ j ∈ Ico M N,
          theta a (j : ℝ) * (1 / Real.log (j : ℝ) - 1 / Real.log ((j : ℝ) + 1)) := by
    rw [hps, hid, ← hth, hpow32]
    ring
  -- (i) the main error term
  have b1 : |(theta a x - c * x * Real.log x ^ (-(1 / 2 : ℝ))) / Real.log x| ≤
      |K| * x * Real.log x ^ (-(7 / 4 : ℝ) + η) := by
    rw [abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
    have hR0 : 0 ≤ Real.log x ^ (-(3 / 4 : ℝ) + η) := Real.rpow_nonneg hLpos.le _
    calc |theta a x - c * x * Real.log x ^ (-(1 / 2 : ℝ))|
        ≤ K * x * Real.log x ^ (-(3 / 4 : ℝ) + η) := h x hxx0
      _ ≤ |K| * x * Real.log x ^ (-(3 / 4 : ℝ) + η) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) hx0.le) hR0
      _ = |K| * x * Real.log x ^ (-(7 / 4 : ℝ) + η) * Real.log x := by rw [hpow74]; ring
  -- (ii) the floor gap
  have b2 : |theta a x * (1 / Real.log (N : ℝ) - 1 / Real.log x)| ≤ B := by
    obtain ⟨d0, d1⟩ := inv_log_diff (N : ℝ) x hN3 hNx hxN
    have hθN := theta_bound a c η K x0 hη1 h (N : ℝ) hNx0 hN3
    rw [← hB] at hθN
    have hLN : 1 ≤ Real.log (N : ℝ) := one_le_log hN3
    have hinv : 1 / Real.log (N : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    rw [abs_mul, abs_of_nonneg d0, hth]
    calc |theta a (N : ℝ)| * (1 / Real.log (N : ℝ) - 1 / Real.log x)
        ≤ (B * N) * (1 / Real.log (N : ℝ) - 1 / Real.log x) :=
          mul_le_mul_of_nonneg_right hθN d0
      _ = B * ((N : ℝ) * (1 / Real.log (N : ℝ) - 1 / Real.log x)) := by ring
      _ ≤ B * (1 / Real.log (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left d1 hB0
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hinv hB0
      _ = B := mul_one B
  -- (iv) the summation-by-parts sum
  have b4 : |∑ j ∈ Ico M N,
        theta a (j : ℝ) * (1 / Real.log (j : ℝ) - 1 / Real.log ((j : ℝ) + 1))| ≤
      B * (4 * x / Real.log x ^ 2 + (Real.sqrt x + 1)) := by
    calc |∑ j ∈ Ico M N,
          theta a (j : ℝ) * (1 / Real.log (j : ℝ) - 1 / Real.log ((j : ℝ) + 1))|
        ≤ ∑ j ∈ Ico M N,
          |theta a (j : ℝ) * (1 / Real.log (j : ℝ) - 1 / Real.log ((j : ℝ) + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Ico M N, B * (1 / Real.log (j : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjM : M ≤ j := (Finset.mem_Ico.mp hj).1
          have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast le_trans hM3 hjM
          have hjx0 : x0 ≤ (j : ℝ) := le_trans hMx0 (by exact_mod_cast hjM)
          obtain ⟨d0, d1⟩ := inv_log_diff (j : ℝ) ((j : ℝ) + 1) hj3 (by linarith) le_rfl
          have hθ := theta_bound a c η K x0 hη1 h (j : ℝ) hjx0 hj3
          rw [← hB] at hθ
          rw [abs_mul, abs_of_nonneg d0]
          calc |theta a (j : ℝ)| * (1 / Real.log (j : ℝ) - 1 / Real.log ((j : ℝ) + 1))
              ≤ (B * j) * (1 / Real.log (j : ℝ) - 1 / Real.log ((j : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right hθ d0
            _ = B * ((j : ℝ) * (1 / Real.log (j : ℝ) - 1 / Real.log ((j : ℝ) + 1))) := by
                ring
            _ ≤ B * (1 / Real.log (j : ℝ) ^ 2) := mul_le_mul_of_nonneg_left d1 hB0
      _ = B * ∑ j ∈ Ico M N, 1 / Real.log (j : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ B * (4 * x / Real.log x ^ 2 + (Real.sqrt x + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hB0
          rw [hN]
          exact sum_inv_log_sq x hx9 M hM3
  -- eventual comparisons
  have hsqrt1 : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hP : Real.log x ^ (7 / 4 - η) ≤ Real.sqrt x := by
    have hb := hX x hxX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul, ← Real.sqrt_eq_rpow] at hb
    exact hb
  have hPpos : 0 < Real.log x ^ (7 / 4 - η) := Real.rpow_pos_of_pos hLpos _
  have hRinv : Real.log x ^ (-(7 / 4 : ℝ) + η) = (Real.log x ^ (7 / 4 - η))⁻¹ := by
    rw [show (-(7 / 4 : ℝ) + η) = -(7 / 4 - η) by ring, Real.rpow_neg hLpos.le]
  have hsqR : Real.sqrt x ≤ x * Real.log x ^ (-(7 / 4 : ℝ) + η) := by
    rw [hRinv, ← div_eq_mul_inv, le_div_iff₀ hPpos]
    calc Real.sqrt x * Real.log x ^ (7 / 4 - η) ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hx0.le
  have h1R : 1 ≤ x * Real.log x ^ (-(7 / 4 : ℝ) + η) := le_trans hsqrt1 hsqR
  have hL2R : 1 / Real.log x ^ 2 ≤ Real.log x ^ (-(7 / 4 : ℝ) + η) := by
    have hm : Real.log x ^ (-(2 : ℝ)) ≤ Real.log x ^ (-(7 / 4 : ℝ) + η) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [Real.rpow_neg hLpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hm
    rw [one_div]
    exact hm
  have hxL2 : 4 * x / Real.log x ^ 2 ≤ 4 * (x * Real.log x ^ (-(7 / 4 : ℝ) + η)) := by
    rw [show 4 * x / Real.log x ^ 2 = 4 * (x * (1 / Real.log x ^ 2)) by ring]
    gcongr
  have hCMabs : |CM| ≤ |CM| * (x * Real.log x ^ (-(7 / 4 : ℝ) + η)) :=
    le_mul_of_one_le_right (abs_nonneg _) h1R
  have e1 : B ≤ B * (x * Real.log x ^ (-(7 / 4 : ℝ) + η)) := le_mul_of_one_le_right hB0 h1R
  have e2 : B * (4 * x / Real.log x ^ 2 + (Real.sqrt x + 1)) ≤
      B * (4 * (x * Real.log x ^ (-(7 / 4 : ℝ) + η)) +
        (x * Real.log x ^ (-(7 / 4 : ℝ) + η) + x * Real.log x ^ (-(7 / 4 : ℝ) + η))) :=
    mul_le_mul_of_nonneg_left (by linarith) hB0
  rw [key]
  calc |(theta a x - c * x * Real.log x ^ (-(1 / 2 : ℝ))) / Real.log x +
        theta a x * (1 / Real.log (N : ℝ) - 1 / Real.log x) + CM +
        ∑ j ∈ Ico M N,
          theta a (j : ℝ) * (1 / Real.log (j : ℝ) - 1 / Real.log ((j : ℝ) + 1))|
      ≤ |(theta a x - c * x * Real.log x ^ (-(1 / 2 : ℝ))) / Real.log x| +
        |theta a x * (1 / Real.log (N : ℝ) - 1 / Real.log x)| + |CM| +
        |∑ j ∈ Ico M N,
          theta a (j : ℝ) * (1 / Real.log (j : ℝ) - 1 / Real.log ((j : ℝ) + 1))| := by
        have t1 := abs_add_le ((theta a x - c * x * Real.log x ^ (-(1 / 2 : ℝ))) / Real.log x +
          theta a x * (1 / Real.log (N : ℝ) - 1 / Real.log x) + CM)
          (∑ j ∈ Ico M N,
            theta a (j : ℝ) * (1 / Real.log (j : ℝ) - 1 / Real.log ((j : ℝ) + 1)))
        have t2 := abs_add_le ((theta a x - c * x * Real.log x ^ (-(1 / 2 : ℝ))) / Real.log x +
          theta a x * (1 / Real.log (N : ℝ) - 1 / Real.log x)) CM
        have t3 := abs_add_le ((theta a x - c * x * Real.log x ^ (-(1 / 2 : ℝ))) / Real.log x)
          (theta a x * (1 / Real.log (N : ℝ) - 1 / Real.log x))
        linarith
    _ ≤ (|K| + 7 * B + |CM|) * x * Real.log x ^ (-(7 / 4 : ℝ) + η) := by
        nlinarith

end PS1464
