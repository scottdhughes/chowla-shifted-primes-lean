import OmFinalPlan
import CramerPlan

/-!
# Proof of `OmFinalPlan.F8` from `CramerPlan.PrimePowers`

`theorem f8_of (hPP : CramerPlan.PrimePowers) : OmFinalPlan.F8`; submit with `--uses <CramerPlan.PrimePowers>`.
Fresh namespace `OmF8Pf1636`; imports the frozen plan file and the frozen `CramerPlan` (the frozen file of the used
node) only. Constants: `C = 100`, `x0 = e^100`.

`L = log x`, `ℓ = log L`, `M = ⌊x/2^J⌋`, `N = ⌊x⌋`, `P p = (p prime ∧ Ω(p+2) = k)`; uniform in every natural `k`.
* `cnt k x = c0 + c1`, `c0 = #{p ∈ [1, M] : P p}`, `c1 = #{p ∈ (M, N] : P p}` (`M ≤ N` as `2^J ≥ 1`);
 `c0 ≤ M ≤ x/2^J ≤ x/L³` (`L³ ≤ 2^J`).
* `SL = A + B`: `A` the primes of `(M, N]` with `P`, `B` the non-primes with `Ω(n+2) = k`.
* `p ∈ (M, N]` gives `x/2^J < p ≤ x`, and `J log 2 ≤ log 2 + 3ℓ` (`2^J ≤ 2L³`), so
 `λ := L − log 2 − 3ℓ ≤ log p ≤ L`: `λ c1 ≤ A ≤ L c1`.
* `0 ≤ B ≤ ∑_{n ≤ N, n not prime} Λ(n) ≤ 2 N^{1/2} log N ≤ 2 x^{1/2} L` (`CramerPlan.PrimePowers` at `N`), and
 `L³ ≤ 48 x^{1/2}` (`(L/2)³/3! ≤ e^{L/2}`), so `B/L ≤ 96 x/L³`.
* `L ≥ 100` gives `ℓ ≥ log 2` and `λ ≥ L/2` (`log L ≤ L/16 − 1 + 4 log 2`).
* Then `cnt − SL/L = c0 + (c1 − A/L) − B/L` with `0 ≤ c1 − A/L ≤ 8 (ℓ/L)(A/L)` and `A ≤ SL`
 (`final_ineq`, pure real arithmetic).
-/

namespace OmF8Pf1636

open Finset

theorem final_ineq (c0 c1 A B L ℓ lam X s : ℝ)
    (hL : 0 < L) (hℓ : 0 ≤ ℓ) (hlam : L / 2 ≤ lam) (hLlam : L - lam ≤ 4 * ℓ)
    (hc0 : 0 ≤ c0) (hc0' : c0 ≤ X) (hc1 : 0 ≤ c1)
    (hA1 : lam * c1 ≤ A) (hA2 : A ≤ L * c1)
    (hB0 : 0 ≤ B) (hB1 : B / L ≤ 96 * X)
    (hs : s = A + B) :
    |c0 + c1 - s / L| ≤ 100 * (ℓ / L) * (s / L) + 100 * X := by
  have hX : 0 ≤ X := le_trans hc0 hc0'
  have hlam0 : 0 < lam := by linarith
  have hA0 : 0 ≤ A := le_trans (mul_nonneg hlam0.le hc1) hA1
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have k2 : (L - lam) * c1 ≤ 4 * ℓ * c1 := mul_le_mul_of_nonneg_right hLlam hc1
  have k3 : L * c1 ≤ 2 * A := by nlinarith
  have k4 : L * (L * c1 - A) ≤ 8 * ℓ * A := by nlinarith
  have k5 : c1 - A / L ≤ 8 * ((ℓ / L) * (A / L)) := by
    have e1 : 8 * ((ℓ / L) * (A / L)) = 8 * ℓ * A / (L * L) := by field_simp
    have e2 : c1 - A / L = L * (L * c1 - A) / (L * L) := by field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right k4 (by positivity)
  have k6 : 0 ≤ c1 - A / L := by
    rw [sub_nonneg, div_le_iff₀ hL]; linarith
  have k7 : (ℓ / L) * (A / L) ≤ (ℓ / L) * (s / L) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hℓ hL.le)
    apply div_le_div_of_nonneg_right _ hL.le
    rw [hs]; linarith
  have k8 : 0 ≤ (ℓ / L) * (s / L) := mul_nonneg (div_nonneg hℓ hL.le) (div_nonneg hs0 hL.le)
  have k9 : 0 ≤ B / L := div_nonneg hB0 hL.le
  have e : c0 + c1 - s / L = c0 + (c1 - A / L) - B / L := by rw [hs, add_div]; ring
  have e' : 100 * (ℓ / L) * (s / L) = 100 * ((ℓ / L) * (s / L)) := by ring
  rw [e, e', abs_le]
  constructor <;> linarith

theorem log_bounds (x : ℝ) (J : ℕ) (hx : 0 < x) (hL : 0 < Real.log x)
    (hJ2 : (2 : ℝ) ^ J ≤ 2 * Real.log x ^ 3) (p : ℕ)
    (hp : p ∈ Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊) :
    Real.log x - Real.log 2 - 3 * Real.log (Real.log x) ≤ Real.log p ∧ Real.log p ≤ Real.log x := by
  rw [Finset.mem_Ioc] at hp
  obtain ⟨h1, h2⟩ := hp
  have hpos2J : (0 : ℝ) < 2 ^ J := by positivity
  have hxJ : x / 2 ^ J < p := by
    have h3 := Nat.lt_floor_add_one (x / 2 ^ J)
    have h1' : (⌊x / 2 ^ J⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast h1
    linarith
  have hp0 : (0 : ℝ) < p := lt_trans (div_pos hx hpos2J) hxJ
  have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast h2) (Nat.floor_le hx.le)
  constructor
  · have l1 : Real.log (x / 2 ^ J) < Real.log p := Real.log_lt_log (div_pos hx hpos2J) hxJ
    rw [Real.log_div hx.ne' hpos2J.ne'] at l1
    have l2 : Real.log ((2 : ℝ) ^ J) ≤ Real.log (2 * Real.log x ^ 3) := Real.log_le_log hpos2J hJ2
    rw [Real.log_mul (by norm_num) (by positivity)] at l2
    simp only [Real.log_pow] at l1 l2
    push_cast at l1 l2
    linarith
  · exact Real.log_le_log hp0 hpx

theorem loglog_facts (L : ℝ) (hL : 100 ≤ L) :
    Real.log 2 ≤ Real.log L ∧ Real.log 2 + 3 * Real.log L ≤ L / 2 := by
  have hL0 : 0 < L := by linarith
  constructor
  · exact Real.log_le_log (by norm_num) (by linarith)
  · have h := Real.log_le_sub_one_of_pos (x := L / 16) (by positivity)
    rw [Real.log_div hL0.ne' (by norm_num)] at h
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [h16] at h
    have := Real.log_two_lt_d9
    linarith

theorem cube_le (x : ℝ) (hx : 0 < x) (hL : 0 ≤ Real.log x) :
    Real.log x ^ 3 ≤ 48 * x ^ (1 / 2 : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (Real.log x / 2) (by positivity) 3
  rw [Real.rpow_def_of_pos hx]
  have e : Real.log x * (1 / 2) = Real.log x / 2 := by ring
  rw [e]
  have e2 : (Real.log x / 2) ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) = Real.log x ^ 3 / 48 := by
    norm_num [Nat.factorial]; ring
  rw [e2] at h
  linarith

theorem f8_of (hPP : CramerPlan.PrimePowers) : OmFinalPlan.F8 := by
  refine ⟨100, Real.exp 100, ?_⟩
  intro x hx0 J hJ1 hJ2 k
  have hx : 0 < x := lt_of_lt_of_le (Real.exp_pos 100) hx0
  have hL100 : 100 ≤ Real.log x := by
    rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hx0
  have hL : 0 < Real.log x := by linarith
  obtain ⟨hℓ2, hℓL⟩ := loglog_facts (Real.log x) hL100
  have hℓ0 : 0 ≤ Real.log (Real.log x) :=
    le_trans (Real.log_nonneg (by norm_num)) hℓ2
  have hpos2J : (0 : ℝ) < 2 ^ J := by positivity
  have hMN : ⌊x / 2 ^ J⌋₊ ≤ ⌊x⌋₊ :=
    Nat.floor_le_floor (div_le_self hx.le (one_le_pow₀ (by norm_num)))
  -- the predicate
  set P : ℕ → Prop := fun p => p.Prime ∧ ArithmeticFunction.cardFactors (p + 2) = k with hP
  -- split cnt
  have hsplit : Icc 1 ⌊x⌋₊ = Icc 1 ⌊x / 2 ^ J⌋₊ ∪ Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 ⌊x / 2 ^ J⌋₊) (Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hcnt : (OmFinal.cnt k x : ℝ) =
      (((Icc 1 ⌊x / 2 ^ J⌋₊).filter P).card : ℝ) + (((Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊).filter P).card : ℝ) := by
    unfold OmFinal.cnt
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    push_cast; rfl
  -- c0
  set c0 : ℝ := (((Icc 1 ⌊x / 2 ^ J⌋₊).filter P).card : ℝ) with hc0def
  have hc0 : 0 ≤ c0 := Nat.cast_nonneg _
  have hc0' : c0 ≤ x / Real.log x ^ 3 := by
    have h1 : ((Icc 1 ⌊x / 2 ^ J⌋₊).filter P).card ≤ ⌊x / 2 ^ J⌋₊ := by
      calc ((Icc 1 ⌊x / 2 ^ J⌋₊).filter P).card ≤ (Icc 1 ⌊x / 2 ^ J⌋₊).card := Finset.card_filter_le _ _
        _ = ⌊x / 2 ^ J⌋₊ := by rw [Nat.card_Icc]; omega
    have h2 : (⌊x / 2 ^ J⌋₊ : ℝ) ≤ x / 2 ^ J := Nat.floor_le (div_nonneg hx.le hpos2J.le)
    have h3 : x / 2 ^ J ≤ x / Real.log x ^ 3 := div_le_div_of_nonneg_left hx.le (by positivity) hJ1
    have h1' : c0 ≤ (⌊x / 2 ^ J⌋₊ : ℝ) := by rw [hc0def]; exact_mod_cast h1
    linarith
  -- c1, A, B as sums over the top range
  set c1 : ℝ := (((Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊).filter P).card : ℝ) with hc1def
  have hc1sum : c1 = ∑ n ∈ Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊, (if P n then (1 : ℝ) else 0) := by
    rw [hc1def, Finset.natCast_card_filter]
  set A : ℝ := ∑ n ∈ Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊, (if P n then ArithmeticFunction.vonMangoldt n else 0) with hAdef
  set B : ℝ := ∑ n ∈ Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊,
    (if ¬ n.Prime ∧ ArithmeticFunction.cardFactors (n + 2) = k then ArithmeticFunction.vonMangoldt n else 0)
    with hBdef
  have hs : OmFinalPlan.SL x J k = A + B := by
    unfold OmFinalPlan.SL
    rw [hAdef, hBdef, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp : n.Prime <;> by_cases hk : ArithmeticFunction.cardFactors (n + 2) = k <;> simp [hP, hp, hk]
  set lam : ℝ := Real.log x - Real.log 2 - 3 * Real.log (Real.log x) with hlamdef
  have hc1 : 0 ≤ c1 := Nat.cast_nonneg _
  have hA1 : lam * c1 ≤ A := by
    rw [hc1sum, Finset.mul_sum, hAdef]
    apply Finset.sum_le_sum
    intro n hn
    by_cases hPn : P n
    · simp only [hPn, ↓reduceIte, mul_one]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hPn.1]
      exact (log_bounds x J hx hL hJ2 n hn).1
    · simp only [hPn, ↓reduceIte, mul_zero, le_refl]
  have hA2 : A ≤ Real.log x * c1 := by
    rw [hc1sum, Finset.mul_sum, hAdef]
    apply Finset.sum_le_sum
    intro n hn
    by_cases hPn : P n
    · simp only [hPn, ↓reduceIte, mul_one]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hPn.1]
      exact (log_bounds x J hx hL hJ2 n hn).2
    · simp only [hPn, ↓reduceIte, mul_zero, le_refl]
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    apply Finset.sum_nonneg
    intro n _
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_refl 0
  have hBpp : B ≤ 2 * (⌊x⌋₊ : ℝ) ^ (1 / 2 : ℝ) * Real.log ⌊x⌋₊ := by
    refine le_trans ?_ (hPP ⌊x⌋₊)
    calc B ≤ ∑ n ∈ Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊, (if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
          rw [hBdef]
          apply Finset.sum_le_sum
          intro n _
          by_cases hp : n.Prime
          · simp [hp]
          · by_cases hk : ArithmeticFunction.cardFactors (n + 2) = k
            · simp [hp, hk]
            · simp [hp, hk, ArithmeticFunction.vonMangoldt_nonneg]
      _ = ∑ n ∈ (Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
          rw [Finset.sum_filter]
      _ ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · apply Finset.filter_subset_filter
            intro n hn
            simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
            omega
          · intro i _ _; exact ArithmeticFunction.vonMangoldt_nonneg
  have hB1 : B / Real.log x ≤ 96 * (x / Real.log x ^ 3) := by
    have hN0 : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
    have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx.le
    have r1 : (⌊x⌋₊ : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hN0 hNx (by norm_num)
    have r2 : Real.log ⌊x⌋₊ ≤ Real.log x := by
      rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h0 | h0
      · rw [h0]; simp; exact hL.le
      · exact Real.log_le_log (by exact_mod_cast h0) hNx
    have r3 : 2 * (⌊x⌋₊ : ℝ) ^ (1 / 2 : ℝ) * Real.log ⌊x⌋₊ ≤ 2 * x ^ (1 / 2 : ℝ) * Real.log x := by
      have := mul_le_mul r1 r2 (Real.log_natCast_nonneg _) (Real.rpow_nonneg hx.le _)
      nlinarith
    have hB2 : B / Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hL]; linarith
    have hsq : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hx]; norm_num
    have hcube := cube_le x hx hL.le
    have h4 : x ^ (1 / 2 : ℝ) ≤ 48 * (x / Real.log x ^ 3) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left hcube (Real.rpow_nonneg hx.le (1 / 2 : ℝ))
      nlinarith
    linarith
  have hlam : Real.log x / 2 ≤ lam := by rw [hlamdef]; linarith
  have hLlam : Real.log x - lam ≤ 4 * Real.log (Real.log x) := by rw [hlamdef]; linarith
  have key := final_ineq c0 c1 A B (Real.log x) (Real.log (Real.log x)) lam (x / Real.log x ^ 3)
    (OmFinalPlan.SL x J k) hL hℓ0 hlam hLlam hc0 hc0' hc1 hA1 hA2 hB0 hB1 hs
  rw [hcnt]
  have e : 100 * x / Real.log x ^ 3 = 100 * (x / Real.log x ^ 3) := by ring
  rw [e]
  exact key

end OmF8Pf1636

