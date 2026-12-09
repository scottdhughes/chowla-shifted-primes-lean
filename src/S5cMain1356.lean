import S5cNorm1356

/-!
# `DkPlan.S5c`

For `k`, `h ≠ 0`: with `M = (2^(k+1))^|h| * exp(k 2^(k+2) Z)`, `Z = ∑' n, n^(-3/2)`, for every real `w` the
weighted sum `∑' m, ‖Uw k h w m‖ m^(-1/2)` is summable (finite support) and at most `M`.

Route. `Nm (∏ U_q) ≤ ∏ Nm U_q` (submultiplicativity, `S5cNorm1356`). With `E = 1 − ind q`, `G = ∑_{i<k} E^i`:
`E^k = 1 − G * ind q` (geometric sum), so for `q ∤ h`,
`U_q = cst a * (cst (1 − c) + cst c * (G * ind q))`, `a = q/(q−1)`, `c = 1/(q−1)`, and
`Nm U_q ≤ a (1 − c) + a c k 2^k q^(-1/2) ≤ 1 + k 2^(k+2) q^(-3/2)`; for `q ∣ h`, `Nm U_q ≤ a 2^k ≤ 2^(k+1)`.
The primes `q ∣ h` in the product are at most `|h|` in number; `∏ (1 + K q^(-3/2)) ≤ exp (K Z)`.
-/

open Finset

namespace S5cPf1356

/-- `Z = ∑' n, n^(-3/2)` (a convergent `p`-series). -/
noncomputable def Z : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))

theorem summable_rpow_three_halves : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
  Real.summable_nat_rpow.mpr (by norm_num)

theorem finSupp_E (q : ℕ) : LSerU1346.FinSupp (1 - DkPlan.ind q) :=
  LSerU1346.finSupp_sub LSerU1346.finSupp_one (LSerU1346.finSupp_ind q)

theorem nm_E {q : ℕ} (hq : 1 ≤ q) : Nm (1 - DkPlan.ind q) ≤ 1 + rho q := by
  calc Nm (1 - DkPlan.ind q) ≤ Nm 1 + Nm (DkPlan.ind q) :=
        nm_sub LSerU1346.finSupp_one (LSerU1346.finSupp_ind q)
    _ = 1 + rho q := by rw [nm_one, nm_ind hq]

theorem nm_E_pow_le {q : ℕ} (hq : 1 ≤ q) (i : ℕ) : Nm ((1 - DkPlan.ind q) ^ i) ≤ 2 ^ i := by
  calc Nm ((1 - DkPlan.ind q) ^ i) ≤ Nm (1 - DkPlan.ind q) ^ i := nm_pow (finSupp_E q) i
    _ ≤ 2 ^ i := by
      apply pow_le_pow_left₀ (nm_nonneg _)
      linarith [nm_E hq, rho_le_one hq]

theorem nm_geom_le {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    Nm (∑ i ∈ range k, (1 - DkPlan.ind q) ^ i) ≤ (k : ℝ) * 2 ^ k := by
  calc Nm (∑ i ∈ range k, (1 - DkPlan.ind q) ^ i) ≤ ∑ i ∈ range k, Nm ((1 - DkPlan.ind q) ^ i) :=
        nm_sum (range k) _ (fun i _ => LSerU1346.finSupp_pow (finSupp_E q) i)
    _ ≤ (range k).card • ((2 : ℝ) ^ k) := by
        apply Finset.sum_le_card_nsmul
        intro i hi
        rw [mem_range] at hi
        calc Nm ((1 - DkPlan.ind q) ^ i) ≤ 2 ^ i := nm_E_pow_le hq i
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hi.le
    _ = (k : ℝ) * 2 ^ k := by rw [card_range, nsmul_eq_mul]

theorem one_sub_cst (c : ℂ) : (1 : ArithmeticFunction ℂ) - DkPlan.cst c = DkPlan.cst (1 - c) := by
  ext n
  rw [S5aPf1345.sub_apply, LSerU1346.cst_apply, LSerU1346.cst_apply]
  by_cases hn : n = 1
  · subst hn
    simp
  · simp [hn, ArithmeticFunction.one_apply_ne hn]

/-- The cancellation at `1`: `1 − c E^k = (1 − c) + c (G * ind q)` with `E = 1 − ind q`, `G = ∑_{i<k} E^i`. -/
theorem key_identity (q k : ℕ) (c : ℂ) :
    1 - DkPlan.cst c * (1 - DkPlan.ind q) ^ k =
      DkPlan.cst (1 - c) +
        DkPlan.cst c * ((∑ i ∈ range k, (1 - DkPlan.ind q) ^ i) * DkPlan.ind q) := by
  have hg := geom_sum_mul (1 - DkPlan.ind q) k
  rw [← one_sub_cst]
  set G := ∑ i ∈ range k, (1 - DkPlan.ind q) ^ i
  set P := (1 - DkPlan.ind q) ^ k
  linear_combination (DkPlan.cst c) * hg

theorem rho_div {q : ℕ} (hq : 1 ≤ q) : rho q / (q : ℝ) = (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold rho
  rw [show (-(3 / 2 : ℝ)) = -(1 / 2 : ℝ) + (-1) by norm_num, Real.rpow_add hq0, Real.rpow_neg_one,
    div_eq_mul_inv]

/-- The scalar inequality: for `r ≥ 2`, `X ≥ 0`: `r/(r−1) ((1 − 1/(r−1)) + X/(r−1)) ≤ 1 + 4X/r`. -/
theorem real_ineq {r X : ℝ} (hr : 2 ≤ r) (hX : 0 ≤ X) :
    r / (r - 1) * ((1 - 1 / (r - 1)) + 1 / (r - 1) * X) ≤ 1 + 4 / r * X := by
  have h1 : 0 < r - 1 := by linarith
  have h0 : 0 < r := by linarith
  have key1 : r / (r - 1) * (1 - 1 / (r - 1)) ≤ 1 := by
    have he : r / (r - 1) * (1 - 1 / (r - 1)) = (r * (r - 2)) / ((r - 1) ^ 2) := by
      field_simp
      ring
    rw [he, div_le_one (by positivity)]
    nlinarith
  have key2 : r / (r - 1) * (1 / (r - 1)) ≤ 4 / r := by
    have he : r / (r - 1) * (1 / (r - 1)) = r / ((r - 1) ^ 2) := by
      field_simp
    rw [he, div_le_div_iff₀ (by positivity) h0]
    nlinarith
  have hsplit : r / (r - 1) * ((1 - 1 / (r - 1)) + 1 / (r - 1) * X) =
      r / (r - 1) * (1 - 1 / (r - 1)) + r / (r - 1) * (1 / (r - 1)) * X := by ring
  rw [hsplit]
  have := mul_le_mul_of_nonneg_right key2 hX
  linarith

/-- The local factor: `Nm U_q ≤ (2^(k+1) if q ∣ h, else 1) * (1 + k 2^(k+2) q^(-3/2))`, `q` prime. -/
theorem nm_Ufac_le (k : ℕ) (h : ℤ) {q : ℕ} (hq : q.Prime) :
    Nm (DkPlan.Ufac k h q) ≤
      (if (q : ℤ) ∣ h then (2 : ℝ) ^ (k + 1) else 1) *
        (1 + ((k : ℝ) * 2 ^ (k + 2)) * (q : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hσ : 0 ≤ (q : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hK : (0 : ℝ) ≤ (k : ℝ) * 2 ^ (k + 2) := by positivity
  have ha : ‖(q : ℂ) / ((q : ℂ) - 1)‖ = (q : ℝ) / ((q : ℝ) - 1) := by
    have he : (q : ℂ) / ((q : ℂ) - 1) = (((q : ℝ) / ((q : ℝ) - 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
  unfold DkPlan.Ufac
  split_ifs with hqh
  · -- `q ∣ h`
    rw [nm_cst_mul, ha]
    have hpow := nm_E_pow_le hq1 k
    have hle : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc (q : ℝ) / ((q : ℝ) - 1) * Nm ((1 - DkPlan.ind q) ^ k) ≤ 2 * 2 ^ k :=
          mul_le_mul hle hpow (nm_nonneg _) (by norm_num)
      _ = 2 ^ (k + 1) * 1 := by ring
      _ ≤ 2 ^ (k + 1) * (1 + ((k : ℝ) * 2 ^ (k + 2)) * (q : ℝ) ^ (-(3 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [mul_nonneg hK hσ]
  · -- `q ∤ h`
    rw [key_identity, nm_cst_mul, ha, one_mul]
    have hc : ‖(1 : ℂ) / ((q : ℂ) - 1)‖ = 1 / ((q : ℝ) - 1) := by
      have he : (1 : ℂ) / ((q : ℂ) - 1) = ((1 / ((q : ℝ) - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [he, Complex.norm_of_nonneg (div_nonneg (by norm_num) (by linarith))]
    have hc1 : ‖(1 : ℂ) - 1 / ((q : ℂ) - 1)‖ = 1 - 1 / ((q : ℝ) - 1) := by
      have he : (1 : ℂ) - 1 / ((q : ℂ) - 1) = ((1 - 1 / ((q : ℝ) - 1) : ℝ) : ℂ) := by push_cast; rfl
      have hnn : 0 ≤ 1 - 1 / ((q : ℝ) - 1) := by
        rw [sub_nonneg, div_le_one (by linarith)]
        linarith
      rw [he, Complex.norm_of_nonneg hnn]
    set G := ∑ i ∈ range k, (1 - DkPlan.ind q) ^ i with hGdef
    have hGf : LSerU1346.FinSupp G :=
      finSupp_sum (range k) _ (fun i _ => LSerU1346.finSupp_pow (finSupp_E q) i)
    have hGI : LSerU1346.FinSupp (G * DkPlan.ind q) := LSerU1346.finSupp_mul hGf (LSerU1346.finSupp_ind q)
    have hsum : Nm (DkPlan.cst (1 - 1 / ((q : ℂ) - 1)) + DkPlan.cst (1 / ((q : ℂ) - 1)) * (G * DkPlan.ind q))
        ≤ (1 - 1 / ((q : ℝ) - 1)) + 1 / ((q : ℝ) - 1) * ((k : ℝ) * 2 ^ k * rho q) := by
      calc Nm (DkPlan.cst (1 - 1 / ((q : ℂ) - 1)) + DkPlan.cst (1 / ((q : ℂ) - 1)) * (G * DkPlan.ind q))
          ≤ Nm (DkPlan.cst (1 - 1 / ((q : ℂ) - 1))) +
              Nm (DkPlan.cst (1 / ((q : ℂ) - 1)) * (G * DkPlan.ind q)) :=
            nm_add (LSerU1346.finSupp_cst _) (LSerU1346.finSupp_mul (LSerU1346.finSupp_cst _) hGI)
        _ = (1 - 1 / ((q : ℝ) - 1)) + 1 / ((q : ℝ) - 1) * Nm (G * DkPlan.ind q) := by
            rw [nm_cst, nm_cst_mul, hc, hc1]
        _ ≤ (1 - 1 / ((q : ℝ) - 1)) + 1 / ((q : ℝ) - 1) * ((k : ℝ) * 2 ^ k * rho q) := by
            have hmul : Nm (G * DkPlan.ind q) ≤ (k : ℝ) * 2 ^ k * rho q := by
              calc Nm (G * DkPlan.ind q) ≤ Nm G * Nm (DkPlan.ind q) :=
                    nm_mul hGf (LSerU1346.finSupp_ind q)
                _ ≤ (k : ℝ) * 2 ^ k * rho q := by
                    rw [nm_ind hq1]
                    exact mul_le_mul_of_nonneg_right (nm_geom_le hq1 k) (rho_nonneg q)
            have hcnn : (0 : ℝ) ≤ 1 / ((q : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
            linarith [mul_le_mul_of_nonneg_left hmul hcnn]
    have hX : 0 ≤ (k : ℝ) * 2 ^ k * rho q := mul_nonneg (by positivity) (rho_nonneg q)
    have hapos : 0 ≤ (q : ℝ) / ((q : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    calc (q : ℝ) / ((q : ℝ) - 1) *
          Nm (DkPlan.cst (1 - 1 / ((q : ℂ) - 1)) + DkPlan.cst (1 / ((q : ℂ) - 1)) * (G * DkPlan.ind q))
        ≤ (q : ℝ) / ((q : ℝ) - 1) *
            ((1 - 1 / ((q : ℝ) - 1)) + 1 / ((q : ℝ) - 1) * ((k : ℝ) * 2 ^ k * rho q)) :=
          mul_le_mul_of_nonneg_left hsum hapos
      _ ≤ 1 + 4 / (q : ℝ) * ((k : ℝ) * 2 ^ k * rho q) := real_ineq hq2 hX
      _ = 1 + ((k : ℝ) * 2 ^ (k + 2)) * (rho q / (q : ℝ)) := by ring
      _ = 1 + ((k : ℝ) * 2 ^ (k + 2)) * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [rho_div hq1]

/-- The uniform bound for the whole product, every real `w`. -/
theorem nm_Uw_le (k : ℕ) (h : ℤ) (hh : h ≠ 0) (w : ℝ) :
    Nm (DkPlan.Uw k h w) ≤ ((2 : ℝ) ^ (k + 1)) ^ h.natAbs * Real.exp (((k : ℝ) * 2 ^ (k + 2)) * Z) := by
  set S := (Icc 1 ⌊w⌋₊).filter Nat.Prime with hSdef
  set K : ℝ := (k : ℝ) * 2 ^ (k + 2) with hKdef
  have hK : 0 ≤ K := by positivity
  have hS : ∀ q ∈ S, q.Prime := fun q hq => (mem_filter.mp hq).2
  have hA : (∏ q ∈ S, (if (q : ℤ) ∣ h then (2 : ℝ) ^ (k + 1) else 1)) ≤ ((2 : ℝ) ^ (k + 1)) ^ h.natAbs := by
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
    calc (S.filter (fun q : ℕ => (q : ℤ) ∣ h)).card ≤ (Icc 1 h.natAbs).card := by
          apply card_le_card
          intro q hq
          rw [mem_filter] at hq
          have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq.1).1).1
          have hdvd : q ∣ h.natAbs := Int.natCast_dvd.mp hq.2
          exact mem_Icc.mpr ⟨hq1, Nat.le_of_dvd (Int.natAbs_pos.mpr hh) hdvd⟩
      _ = h.natAbs := by rw [Nat.card_Icc]; omega
  have hB : (∏ q ∈ S, (1 + K * (q : ℝ) ^ (-(3 / 2 : ℝ)))) ≤ Real.exp (K * Z) := by
    calc (∏ q ∈ S, (1 + K * (q : ℝ) ^ (-(3 / 2 : ℝ))))
        ≤ ∏ q ∈ S, Real.exp (K * (q : ℝ) ^ (-(3 / 2 : ℝ))) := by
          apply prod_le_prod₀
          · intro q _
            have := Real.rpow_nonneg (Nat.cast_nonneg q) (-(3 / 2 : ℝ))
            positivity
          · intro q _
            linarith [Real.add_one_le_exp (K * (q : ℝ) ^ (-(3 / 2 : ℝ)))]
      _ = Real.exp (∑ q ∈ S, K * (q : ℝ) ^ (-(3 / 2 : ℝ))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (K * Z) := by
          rw [Real.exp_le_exp, ← mul_sum]
          apply mul_le_mul_of_nonneg_left _ hK
          exact summable_rpow_three_halves.sum_le_tsum S
            (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)
  have hAnn : 0 ≤ ∏ q ∈ S, (if (q : ℤ) ∣ h then (2 : ℝ) ^ (k + 1) else 1) := by
    apply prod_nonneg
    intro q _
    split_ifs <;> positivity
  calc Nm (DkPlan.Uw k h w) ≤ ∏ q ∈ S, Nm (DkPlan.Ufac k h q) :=
        nm_prod S _ (fun q _ => LSerU1346.finSupp_Ufac k h q)
    _ ≤ ∏ q ∈ S, ((if (q : ℤ) ∣ h then (2 : ℝ) ^ (k + 1) else 1) *
          (1 + K * (q : ℝ) ^ (-(3 / 2 : ℝ)))) :=
        prod_le_prod₀ (fun q _ => nm_nonneg _) (fun q hq => nm_Ufac_le k h (hS q hq))
    _ = (∏ q ∈ S, (if (q : ℤ) ∣ h then (2 : ℝ) ^ (k + 1) else 1)) *
          ∏ q ∈ S, (1 + K * (q : ℝ) ^ (-(3 / 2 : ℝ))) := prod_mul_distrib
    _ ≤ ((2 : ℝ) ^ (k + 1)) ^ h.natAbs * Real.exp (K * Z) :=
        mul_le_mul hA hB (prod_nonneg fun q _ => by
          have := Real.rpow_nonneg (Nat.cast_nonneg q) (-(3 / 2 : ℝ))
          positivity) (by positivity)

/-- `DkPlan.S5c`, with `M = (2^(k+1))^|h| exp(k 2^(k+2) Z)`. -/
theorem s5c : DkPlan.S5c := by
  intro k h _ hh
  refine ⟨((2 : ℝ) ^ (k + 1)) ^ h.natAbs * Real.exp (((k : ℝ) * 2 ^ (k + 2)) * Z), fun w => ⟨?_, ?_⟩⟩
  · obtain ⟨B, hB⟩ := LSerU1346.finSupp_prod ((Icc 1 ⌊w⌋₊).filter Nat.Prime) (DkPlan.Ufac k h)
      (fun q _ => LSerU1346.finSupp_Ufac k h q)
    exact summable_of_bd (f := DkPlan.Uw k h w) hB
  · exact nm_Uw_le k h hh w

end S5cPf1356
