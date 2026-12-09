import DkPlan

/-!
# Proof of `DkPlan.EvalI` from `DkPlan.Eval` (node n23 of DkModel, issue unit)

Fix `k ≥ 1`, `h ≠ 0`, and let `CE` be the constant of `Eval`. Put `H = |h| + 1`, `x0 = 2H`.
For `x ≥ x0` let `n = ⌊x⌋₊`, `J = n + h` (an integer `≥ 1`), `m = J.toNat`, `X = m` (a real number).
* `|X − x| ≤ H`, hence `x/2 ≤ X ≤ 2x`, `X ≥ 1`, `⌊X⌋₊ = m`.
* `∑_{N ∈ Icc 1 m} = ∑_{N ∈ Ioc 0 h.toNat} + ∑_{N ∈ Ival x h}` (`Ival x h = Ioc h.toNat m`, `h.toNat ≤ m`).
* The terms `N ≤ h.toNat` are bounded by `Sh · cZ(w)`, `Sh = ∑_{N ≤ h.toNat} ‖d_k N‖`, as `0 ≤ v ≤ cZ`.
* `Eval` at `X`: its error at `X` is at most `2^k` times its error at `x`.
* Main term: `Q k h T = ∑_{j<k} T^j d_j` (`Q_eq`), and for `j < k`,
 `|X (log X)^j − x (log x)^j| ≤ 3 k H (1 + log x)^{k−1}` (`term_bound`), using
 `|log X − log x| ≤ 2H/x` and `|a^j − b^j| ≤ |a − b| j max(|a|,|b|)^{j−1}`.
* `(1 + log x)^{k−1} ≤ (2k)^{k−1} x^{1−1/(2k)}` (`log_pow_le`), from `1 + t ≤ e^t` at `t = log x/(2k)`.
The constant is `C = 2^k |CE| + B (3 k H) (2k)^{k−1} + Sh`, `B = ∑_{j<k} ‖d_j‖`.
-/

namespace EvalI1359

open Finset

/-- `cZ w ≥ 0`. -/
theorem cZ_nonneg (w : ℝ) : 0 ≤ DkModel.cZ w := by
  unfold DkModel.cZ
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_nonneg <;> linarith

/-- `0 ≤ v(N) ≤ cZ(w)`. -/
theorem vw_nonneg_le (h : ℤ) (w : ℝ) (N : ℕ) :
    0 ≤ DkPlan.vw h w N ∧ DkPlan.vw h w N ≤ DkModel.cZ w := by
  have hc := cZ_nonneg w
  have hfac : ∀ q ∈ (DkPlan.PP w h).filter (fun q : ℕ => ¬ q ∣ N),
      0 ≤ (1 - 1 / ((q : ℝ) - 1)) ∧ (1 - 1 / ((q : ℝ) - 1)) ≤ 1 := by
    intro q hq
    have hqP : q.Prime := by
      unfold DkPlan.PP at hq
      simp only [Finset.mem_filter] at hq
      exact hq.1.1.2
    have hq2 : (2:ℝ) ≤ (q:ℝ) := by exact_mod_cast hqP.two_le
    have hpos : (0:ℝ) < (q:ℝ) - 1 := by linarith
    have h1 : 1 / ((q:ℝ) - 1) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    have h0 : 0 < 1 / ((q:ℝ) - 1) := by positivity
    constructor <;> linarith
  have hp0 : 0 ≤ ∏ q ∈ (DkPlan.PP w h).filter (fun q : ℕ => ¬ q ∣ N), (1 - 1 / ((q : ℝ) - 1)) :=
    Finset.prod_nonneg (fun q hq => (hfac q hq).1)
  have hp1 : ∏ q ∈ (DkPlan.PP w h).filter (fun q : ℕ => ¬ q ∣ N), (1 - 1 / ((q : ℝ) - 1)) ≤ 1 :=
    Finset.prod_le_one₀ (fun q hq => (hfac q hq).1) (fun q hq => (hfac q hq).2)
  unfold DkPlan.vw
  split_ifs with hcop
  · rw [mul_one]
    exact ⟨mul_nonneg hc hp0, mul_le_of_le_one_right hc hp1⟩
  · simp [hc]

/-- The coefficients of `Q k h`: `d_j = resCoeff k (A k h) (k − 1 − j) / j!`. -/
noncomputable def dco (k : ℕ) (h : ℤ) (j : ℕ) : ℂ :=
  Titch.resCoeff k (Titch.A k h) (k - 1 - j) / (j.factorial : ℂ)

/-- `Q k h T = ∑_{j<k} T^j d_j`. -/
theorem Q_eq (k : ℕ) (h : ℤ) (T : ℝ) :
    Titch.Q k h T = ∑ j ∈ range k, ((T ^ j : ℝ) : ℂ) * dco k h j := by
  unfold Titch.Q Titch.ResPoly dco
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- The change of the main term, coefficient by coefficient. -/
theorem main_change (k : ℕ) (h : ℤ) (X x : ℝ) :
    (X : ℂ) * Titch.Q k h (Real.log X) - (x : ℂ) * Titch.Q k h (Real.log x) =
      ∑ j ∈ range k, ((X * Real.log X ^ j - x * Real.log x ^ j : ℝ) : ℂ) * dco k h j := by
  rw [Q_eq, Q_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- One coefficient of the change of the main term. -/
theorem term_bound (k j : ℕ) (hj : j < k) (X x H : ℝ) (hx : 1 ≤ x) (hX1 : 1 ≤ X)
    (hXx : |X - x| ≤ H) (hlog : |Real.log X - Real.log x| ≤ 2 * H / x)
    (hlX : Real.log X ≤ 1 + Real.log x) :
    |X * Real.log X ^ j - x * Real.log x ^ j| ≤ 3 * k * H * (1 + Real.log x) ^ (k - 1) := by
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hLX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hR1 : 1 ≤ 1 + Real.log x := by linarith
  have hH : 0 ≤ H := le_trans (abs_nonneg _) hXx
  have hx0 : 0 < x := by linarith
  have hRk : 0 ≤ (1 + Real.log x) ^ (k - 1) := pow_nonneg (by linarith) _
  have hpowX : Real.log X ^ j ≤ (1 + Real.log x) ^ (k - 1) := by
    calc Real.log X ^ j ≤ (1 + Real.log x) ^ j := pow_le_pow_left₀ hLX hlX j
      _ ≤ (1 + Real.log x) ^ (k - 1) := pow_le_pow_right₀ hR1 (by omega)
  have hmax : max |Real.log X| |Real.log x| ≤ 1 + Real.log x := by
    rw [abs_of_nonneg hLX, abs_of_nonneg hL]
    exact max_le hlX (by linarith)
  have hdiff : |Real.log X ^ j - Real.log x ^ j| ≤ 2 * H / x * k * (1 + Real.log x) ^ (k - 1) := by
    calc |Real.log X ^ j - Real.log x ^ j|
        ≤ |Real.log X - Real.log x| * j * max |Real.log X| |Real.log x| ^ (j - 1) :=
          abs_pow_sub_pow_le _ _ _
      _ ≤ (2 * H / x) * k * (1 + Real.log x) ^ (k - 1) := by
        apply mul_le_mul
        · apply mul_le_mul hlog (by exact_mod_cast hj.le) (Nat.cast_nonneg _) (by positivity)
        · calc max |Real.log X| |Real.log x| ^ (j - 1) ≤ (1 + Real.log x) ^ (j - 1) :=
                pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax _
            _ ≤ (1 + Real.log x) ^ (k - 1) := pow_le_pow_right₀ hR1 (by omega)
        · exact pow_nonneg (le_max_of_le_left (abs_nonneg _)) _
        · positivity
  have hsplit : X * Real.log X ^ j - x * Real.log x ^ j =
      (X - x) * Real.log X ^ j + x * (Real.log X ^ j - Real.log x ^ j) := by ring
  have hxx : x * (2 * H / x * k * (1 + Real.log x) ^ (k - 1)) =
      2 * H * k * (1 + Real.log x) ^ (k - 1) := by
    field_simp
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hP : 0 ≤ H * (1 + Real.log x) ^ (k - 1) := mul_nonneg hH hRk
  rw [hsplit]
  calc |(X - x) * Real.log X ^ j + x * (Real.log X ^ j - Real.log x ^ j)|
      ≤ |(X - x) * Real.log X ^ j| + |x * (Real.log X ^ j - Real.log x ^ j)| := abs_add_le _ _
    _ = |X - x| * Real.log X ^ j + x * |Real.log X ^ j - Real.log x ^ j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hLX j), abs_of_pos hx0]
    _ ≤ H * (1 + Real.log x) ^ (k - 1) + x * (2 * H / x * k * (1 + Real.log x) ^ (k - 1)) := by
        apply add_le_add
        · exact mul_le_mul hXx hpowX (pow_nonneg hLX j) hH
        · exact mul_le_mul_of_nonneg_left hdiff hx0.le
    _ = H * (1 + Real.log x) ^ (k - 1) + 2 * H * k * (1 + Real.log x) ^ (k - 1) := by
        rw [hxx]
    _ ≤ 3 * k * H * (1 + Real.log x) ^ (k - 1) := by
        nlinarith

/-- `(1 + log x)^{k−1} ≤ (2k)^{k−1} x^{1−1/(2k)}` for `x ≥ 1`. -/
theorem log_pow_le (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 1 ≤ x) :
    (1 + Real.log x) ^ (k - 1) ≤ (2 * k) ^ (k - 1) * x ^ (1 - 1 / (2 * (k : ℝ))) := by
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have h1 : 1 + Real.log x ≤ 2 * k * Real.exp (Real.log x / (2 * k)) := by
    have h2 := Real.add_one_le_exp (Real.log x / (2 * k))
    have e : 2 * k * (Real.log x / (2 * k) + 1) = Real.log x + 2 * k := by
      field_simp
    have h3 : 2 * k * (Real.log x / (2 * k) + 1) ≤ 2 * k * Real.exp (Real.log x / (2 * k)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  calc (1 + Real.log x) ^ (k - 1) ≤ (2 * k * Real.exp (Real.log x / (2 * k))) ^ (k - 1) :=
        pow_le_pow_left₀ (by linarith) h1 _
    _ = (2 * k) ^ (k - 1) * Real.exp (((k - 1 : ℕ) : ℝ) * (Real.log x / (2 * k))) := by
        rw [mul_pow, Real.exp_nat_mul]
    _ ≤ (2 * k) ^ (k - 1) * x ^ (1 - 1 / (2 * (k : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.rpow_def_of_pos (by linarith)]
        apply Real.exp_le_exp.2
        have hc : ((k - 1 : ℕ) : ℝ) = (k:ℝ) - 1 := by
          rw [Nat.cast_sub hk]; simp
        rw [hc]
        have e2 : ((k:ℝ) - 1) * (Real.log x / (2 * k)) = Real.log x * (1 / 2 - 1 / (2 * k)) := by
          field_simp
        rw [e2]
        apply mul_le_mul_of_nonneg_left _ hL
        linarith

/-- `DkPlan.EvalI` from `DkPlan.Eval`. -/
theorem evalI (hE : DkPlan.Eval) : DkPlan.EvalI := by
  intro hD hT k h hk hh
  obtain ⟨CE, hCE⟩ := hE hD hT k h hk hh
  refine ⟨2 ^ k * |CE| + (∑ j ∈ range k, ‖dco k h j‖) * (3 * k * (|(h:ℝ)| + 1)) * (2 * k) ^ (k - 1) +
      ∑ N ∈ Ioc 0 h.toNat, ‖Titch.dk k N‖, 2 * (|(h:ℝ)| + 1), ?_⟩
  intro x w hx hw hhw
  set H : ℝ := |(h:ℝ)| + 1 with hHdef
  set B : ℝ := ∑ j ∈ range k, ‖dco k h j‖ with hBdef
  set Sh : ℝ := ∑ N ∈ Ioc 0 h.toNat, ‖Titch.dk k N‖ with hShdef
  set f : ℕ → ℂ := fun N => Titch.dk k N * ((DkPlan.vw h w N : ℝ) : ℂ) with hfdef
  have hhabs0 : 0 ≤ |(h:ℝ)| := abs_nonneg _
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hhl : -|(h:ℝ)| ≤ (h:ℝ) := neg_abs_le _
  have hhu : (h:ℝ) ≤ |(h:ℝ)| := le_abs_self _
  -- the shifted endpoint
  set n : ℕ := ⌊x⌋₊ with hndef
  have hn1 : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hn2 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  set J : ℤ := (n : ℤ) + h with hJdef
  have hJr : (J : ℝ) = (n : ℝ) + (h : ℝ) := by rw [hJdef]; push_cast; ring
  have hJpos : 0 < J := by
    have : (0:ℝ) < (J:ℝ) := by rw [hJr]; linarith
    exact_mod_cast this
  set m : ℕ := J.toNat with hmdef
  have hmJ : ((m : ℕ) : ℤ) = J := Int.toNat_of_nonneg hJpos.le
  have hXr : ((m : ℕ) : ℝ) = (n : ℝ) + (h : ℝ) := by
    rw [← hJr, ← hmJ]; push_cast; rfl
  set X : ℝ := ((m : ℕ) : ℝ) with hXdef
  have hXx : |X - x| ≤ H := by
    rw [abs_le]; constructor <;> linarith
  have hXlo : x / 2 ≤ X := by
    have := (abs_le.1 hXx).1; linarith
  have hXhi : X ≤ 2 * x := by
    have := (abs_le.1 hXx).2; linarith
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  -- logarithms
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have hlX : Real.log X ≤ 1 + Real.log x := by
    have h1 : Real.log X ≤ Real.log (2 * x) := Real.log_le_log hX0 hXhi
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    linarith
  have hlog : |Real.log X - Real.log x| ≤ 2 * H / x := by
    rw [abs_le]
    constructor
    · have h1 : Real.log (x / X) ≤ x / X - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hX0)
      rw [Real.log_div hx0.ne' hX0.ne'] at h1
      have h2 : x / X - 1 ≤ 2 * H / x := by
        rw [div_sub_one hX0.ne', div_le_div_iff₀ hX0 hx0]
        have h3 := (abs_le.1 hXx).1
        nlinarith [mul_nonneg hx0.le (show 0 ≤ H - (x - X) by linarith),
          mul_nonneg hH0 (show 0 ≤ 2 * X - x by linarith)]
      linarith
    · have h1 : Real.log (X / x) ≤ X / x - 1 := Real.log_le_sub_one_of_pos (div_pos hX0 hx0)
      rw [Real.log_div hX0.ne' hx0.ne'] at h1
      have h2 : X / x - 1 ≤ 2 * H / x := by
        rw [div_sub_one hx0.ne']
        apply div_le_div_of_nonneg_right _ hx0.le
        have := (abs_le.1 hXx).2; linarith
      linarith
  -- the split of the sum
  have hfloorX : ⌊X⌋₊ = m := Nat.floor_natCast m
  have hIval : DkPlan.Ival x h = Ioc h.toNat m := rfl
  have hle : h.toNat ≤ m := Int.toNat_le_toNat (by omega)
  have hIcc : Icc 1 m = Ioc 0 m := by ext N; simp; omega
  have hsplit : ∑ N ∈ Icc 1 ⌊X⌋₊, f N = ∑ N ∈ Ioc 0 h.toNat, f N + ∑ N ∈ DkPlan.Ival x h, f N := by
    rw [hfloorX, hIcc, hIval, Finset.sum_Ioc_consecutive f (Nat.zero_le _) hle]
  -- positivity facts
  have hw0 : 0 < w := by linarith
  have hlw : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ha0 : 0 ≤ 1 - 1 / (2 * (k : ℝ)) := by
    have : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have ha1 : 1 - 1 / (2 * (k : ℝ)) ≤ 1 := by
    have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
    linarith
  have hPw : 0 ≤ Real.log w ^ (k - 1) / w := div_nonneg (pow_nonneg hlw _) hw0.le
  have hPx : 0 ≤ x * (1 + Real.log x) ^ (k - 1) * Real.log w ^ (k - 1) / w :=
    div_nonneg (mul_nonneg (mul_nonneg hx0.le (pow_nonneg (by linarith) _)) (pow_nonneg hlw _)) hw0.le
  have hRx : 0 ≤ x ^ (1 - 1 / (2 * (k : ℝ))) := Real.rpow_nonneg hx0.le _
  have hcZ : 0 ≤ DkModel.cZ w := cZ_nonneg w
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hSh0 : 0 ≤ Sh := Finset.sum_nonneg (fun N _ => norm_nonneg _)
  -- Eval at X, error moved to x
  have hEX : X * (1 + Real.log X) ^ (k - 1) * Real.log w ^ (k - 1) / w + X ^ (1 - 1 / (2 * (k : ℝ))) ≤
      2 ^ k * (x * (1 + Real.log x) ^ (k - 1) * Real.log w ^ (k - 1) / w +
        x ^ (1 - 1 / (2 * (k : ℝ)))) := by
    have e1 : (1 + Real.log X) ^ (k - 1) ≤ 2 ^ (k - 1) * (1 + Real.log x) ^ (k - 1) := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (by linarith); linarith
    have e2 : X * (1 + Real.log X) ^ (k - 1) ≤ 2 ^ k * (x * (1 + Real.log x) ^ (k - 1)) := by
      have hk' : (2:ℝ) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hk']
      calc X * (1 + Real.log X) ^ (k - 1) ≤ (2 * x) * (2 ^ (k - 1) * (1 + Real.log x) ^ (k - 1)) :=
            mul_le_mul hXhi e1 (pow_nonneg (by linarith) _) (by positivity)
        _ = 2 * 2 ^ (k - 1) * (x * (1 + Real.log x) ^ (k - 1)) := by ring
    have e3 : X ^ (1 - 1 / (2 * (k : ℝ))) ≤ 2 ^ k * x ^ (1 - 1 / (2 * (k : ℝ))) := by
      calc X ^ (1 - 1 / (2 * (k : ℝ))) ≤ (2 * x) ^ (1 - 1 / (2 * (k : ℝ))) :=
            Real.rpow_le_rpow hX0.le hXhi ha0
        _ = 2 ^ (1 - 1 / (2 * (k : ℝ))) * x ^ (1 - 1 / (2 * (k : ℝ))) :=
            Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 2 ^ k * x ^ (1 - 1 / (2 * (k : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ hRx
            calc (2:ℝ) ^ (1 - 1 / (2 * (k : ℝ))) ≤ 2 ^ (1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
              _ = 2 := Real.rpow_one 2
              _ ≤ 2 ^ k := by
                  calc (2:ℝ) = 2 ^ 1 := (pow_one 2).symm
                    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have e4 : X * (1 + Real.log X) ^ (k - 1) * Real.log w ^ (k - 1) / w ≤
        2 ^ k * (x * (1 + Real.log x) ^ (k - 1) * Real.log w ^ (k - 1) / w) := by
      have := mul_le_mul_of_nonneg_right e2 hPw
      calc X * (1 + Real.log X) ^ (k - 1) * Real.log w ^ (k - 1) / w
          = X * (1 + Real.log X) ^ (k - 1) * (Real.log w ^ (k - 1) / w) := by ring
        _ ≤ 2 ^ k * (x * (1 + Real.log x) ^ (k - 1)) * (Real.log w ^ (k - 1) / w) := this
        _ = 2 ^ k * (x * (1 + Real.log x) ^ (k - 1) * Real.log w ^ (k - 1) / w) := by ring
    rw [mul_add]
    exact add_le_add e4 e3
  have hEv := hCE X w hX1 hw hhw
  have hEvalB : ‖∑ N ∈ Icc 1 ⌊X⌋₊, f N - (X : ℂ) * Titch.Q k h (Real.log X)‖ ≤
      2 ^ k * |CE| * (x * (1 + Real.log x) ^ (k - 1) * Real.log w ^ (k - 1) / w +
        x ^ (1 - 1 / (2 * (k : ℝ)))) := by
    have hE0 : 0 ≤ X * (1 + Real.log X) ^ (k - 1) * Real.log w ^ (k - 1) / w +
        X ^ (1 - 1 / (2 * (k : ℝ))) :=
      add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hX0.le (pow_nonneg (by linarith) _))
        (pow_nonneg hlw _)) hw0.le) (Real.rpow_nonneg hX0.le _)
    calc ‖∑ N ∈ Icc 1 ⌊X⌋₊, f N - (X : ℂ) * Titch.Q k h (Real.log X)‖
        ≤ CE * (X * (1 + Real.log X) ^ (k - 1) * Real.log w ^ (k - 1) / w +
          X ^ (1 - 1 / (2 * (k : ℝ)))) := hEv
      _ ≤ |CE| * (X * (1 + Real.log X) ^ (k - 1) * Real.log w ^ (k - 1) / w +
          X ^ (1 - 1 / (2 * (k : ℝ)))) := mul_le_mul_of_nonneg_right (le_abs_self CE) hE0
      _ ≤ |CE| * (2 ^ k * (x * (1 + Real.log x) ^ (k - 1) * Real.log w ^ (k - 1) / w +
          x ^ (1 - 1 / (2 * (k : ℝ))))) := mul_le_mul_of_nonneg_left hEX (abs_nonneg CE)
      _ = 2 ^ k * |CE| * (x * (1 + Real.log x) ^ (k - 1) * Real.log w ^ (k - 1) / w +
          x ^ (1 - 1 / (2 * (k : ℝ)))) := by ring
  -- the terms N ≤ max(0,h)
  have hlow : ‖∑ N ∈ Ioc 0 h.toNat, f N‖ ≤ Sh * DkModel.cZ w := by
    calc ‖∑ N ∈ Ioc 0 h.toNat, f N‖ ≤ ∑ N ∈ Ioc 0 h.toNat, ‖f N‖ := norm_sum_le _ _
      _ ≤ ∑ N ∈ Ioc 0 h.toNat, ‖Titch.dk k N‖ * DkModel.cZ w := by
          apply Finset.sum_le_sum
          intro N _
          have hv := vw_nonneg_le h w N
          show ‖Titch.dk k N * ((DkPlan.vw h w N : ℝ) : ℂ)‖ ≤ ‖Titch.dk k N‖ * DkModel.cZ w
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
          exact mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)
      _ = Sh * DkModel.cZ w := by rw [Finset.sum_mul]
  -- the change of the main term
  have hmain : ‖(X : ℂ) * Titch.Q k h (Real.log X) - (x : ℂ) * Titch.Q k h (Real.log x)‖ ≤
      B * (3 * k * H) * (2 * k) ^ (k - 1) * x ^ (1 - 1 / (2 * (k : ℝ))) := by
    rw [main_change]
    calc ‖∑ j ∈ range k, ((X * Real.log X ^ j - x * Real.log x ^ j : ℝ) : ℂ) * dco k h j‖
        ≤ ∑ j ∈ range k, ‖((X * Real.log X ^ j - x * Real.log x ^ j : ℝ) : ℂ) * dco k h j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ range k, (3 * k * H * (1 + Real.log x) ^ (k - 1)) * ‖dco k h j‖ := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact term_bound k j (Finset.mem_range.1 hj) X x H hx1 hX1 hXx hlog hlX
      _ = B * (3 * k * H) * (1 + Real.log x) ^ (k - 1) := by rw [← Finset.mul_sum]; ring
      _ ≤ B * (3 * k * H) * ((2 * k) ^ (k - 1) * x ^ (1 - 1 / (2 * (k : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left (log_pow_le k hk x hx1)
          exact mul_nonneg hB0 (by positivity)
      _ = B * (3 * k * H) * (2 * k) ^ (k - 1) * x ^ (1 - 1 / (2 * (k : ℝ))) := by ring
  -- assemble
  have hdecomp : ∑ N ∈ DkPlan.Ival x h, f N - (x : ℂ) * Titch.Q k h (Real.log x) =
      (∑ N ∈ Icc 1 ⌊X⌋₊, f N - (X : ℂ) * Titch.Q k h (Real.log X)) - ∑ N ∈ Ioc 0 h.toNat, f N +
        ((X : ℂ) * Titch.Q k h (Real.log X) - (x : ℂ) * Titch.Q k h (Real.log x)) := by
    rw [hsplit]; ring
  have hT0 : 0 ≤ B * (3 * k * H) * (2 * k) ^ (k - 1) := by
    have : (0:ℝ) ≤ 3 * k * H := by positivity
    exact mul_nonneg (mul_nonneg hB0 this) (by positivity)
  have hC0 : 0 ≤ 2 ^ k * |CE| := by positivity
  show ‖∑ N ∈ DkPlan.Ival x h, f N - (x : ℂ) * Titch.Q k h (Real.log x)‖ ≤ _
  rw [hdecomp]
  calc ‖(∑ N ∈ Icc 1 ⌊X⌋₊, f N - (X : ℂ) * Titch.Q k h (Real.log X)) - ∑ N ∈ Ioc 0 h.toNat, f N +
        ((X : ℂ) * Titch.Q k h (Real.log X) - (x : ℂ) * Titch.Q k h (Real.log x))‖
      ≤ ‖(∑ N ∈ Icc 1 ⌊X⌋₊, f N - (X : ℂ) * Titch.Q k h (Real.log X)) - ∑ N ∈ Ioc 0 h.toNat, f N‖ +
        ‖(X : ℂ) * Titch.Q k h (Real.log X) - (x : ℂ) * Titch.Q k h (Real.log x)‖ := norm_add_le _ _
    _ ≤ ‖∑ N ∈ Icc 1 ⌊X⌋₊, f N - (X : ℂ) * Titch.Q k h (Real.log X)‖ + ‖∑ N ∈ Ioc 0 h.toNat, f N‖ +
        ‖(X : ℂ) * Titch.Q k h (Real.log X) - (x : ℂ) * Titch.Q k h (Real.log x)‖ := by
        have := norm_sub_le (∑ N ∈ Icc 1 ⌊X⌋₊, f N - (X : ℂ) * Titch.Q k h (Real.log X))
          (∑ N ∈ Ioc 0 h.toNat, f N)
        linarith
    _ ≤ 2 ^ k * |CE| * (x * (1 + Real.log x) ^ (k - 1) * Real.log w ^ (k - 1) / w +
          x ^ (1 - 1 / (2 * (k : ℝ)))) + Sh * DkModel.cZ w +
        B * (3 * k * H) * (2 * k) ^ (k - 1) * x ^ (1 - 1 / (2 * (k : ℝ))) := by
        linarith
    _ ≤ (2 ^ k * |CE| + B * (3 * k * H) * (2 * k) ^ (k - 1) + Sh) *
        (x * (1 + Real.log x) ^ (k - 1) * Real.log w ^ (k - 1) / w + x ^ (1 - 1 / (2 * (k : ℝ))) +
          DkModel.cZ w) := by
        nlinarith [mul_nonneg hC0 hcZ, mul_nonneg hT0 (add_nonneg hPx hcZ),
          mul_nonneg hSh0 (add_nonneg hPx hRx)]

end EvalI1359
