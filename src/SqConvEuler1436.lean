import SqConvOutside1436
import SqConvMoment1436
import SqConvScalar1436

noncomputable section
open Finset ArithmeticFunction Classical
namespace SqConv1436

theorem sparse_divisor_pow_le (α : ℕ → ℂ) (t : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (weight (sparse α) t * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p ^ k) ≤
      1 + ‖α p‖ * ((p ^ ell p : ℕ) : ℝ) ^ t := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  calc
    _ ≤ ∑ i ∈ insert (ell p) (range (k + 1)), weight (sparse α) t (p ^ i) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_insert _ _)
      intro i hi hnot
      exact weight_nonneg _ _ _
    _ = _ := by
      have he0 : ell p ≠ 0 := (ell_pos p).ne'
      rw [sum_eq_add_of_mem 0 (ell p) (by simp) (mem_insert_self _ _) he0.symm]
      · simp [weight_apply, sparse_pow α hp, spike, he0]
      · intro i hi hne
        simp [weight_apply, sparse_pow α hp, spike, hne.1, hne.2]

theorem ell_rpow_le {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ((p ^ ell p : ℕ) : ℝ) ^ (ε - 1) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le)
  have he : (1 : ℝ) ≤ ell p := by exact_mod_cast ell_pos p
  have hm := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ (ell p : ℝ))
  nlinarith

theorem norm_alpha_bad {r M D p : ℕ} (ψ : DirichletCharacter ℂ r) (hr : 1 ≤ r)
    (w : ℝ) (hpM : p ∣ M) : ‖alpha M D ψ w p‖ ≤ 1 := by
  haveI : NeZero r := ⟨by omega⟩
  have hnot : ¬ active M r w p := fun h => h.2 (dvd_mul_of_dvd_left hpM r)
  unfold alpha
  split_ifs <;> simp only [norm_neg, norm_pow, norm_zero]
  · exact pow_le_one₀ (norm_nonneg _) (ψ.norm_le_one _)
  · exact zero_le_one

theorem norm_alpha_good {r M D p : ℕ} (ψ : DirichletCharacter ℂ r) (hr : 1 ≤ r)
    (w : ℝ) (hD : D ∣ M) (hpM : ¬ p ∣ M) (hp3 : 3 ≤ p) :
    ‖alpha M D ψ w p‖ ≤ 1 / ((p : ℝ) - 2) := by
  haveI : NeZero r := ⟨by omega⟩
  have hpD : ¬ p ∣ D := fun h => hpM (h.trans hD)
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hn : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
    have hc : (p : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [alpha, if_neg hpD]
  split_ifs
  · rw [norm_div, norm_pow, hn]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (ψ.norm_le_one _)) (by linarith)
  · simp only [norm_zero]
    exact one_div_nonneg.mpr (by linarith)

theorem good_local_le {r M D p : ℕ} (ψ : DirichletCharacter ℂ r) (hr : 1 ≤ r)
    (w : ℝ) (hD : D ∣ M) (hpM : ¬ p ∣ M) (hp3 : 3 ≤ p) (hp : p.Prime)
    {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ‖alpha M D ψ w p‖ * ((p ^ ell p : ℕ) : ℝ) ^ (ε - 1) ≤
      3 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p : ℝ) := by positivity
  have hd : 1 / ((p : ℝ) - 2) ≤ 3 / (p : ℝ) :=
    SqConvScalar1436.denominator_bound _ hpR
  calc
    _ ≤ (1 / ((p : ℝ) - 2)) * (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul (norm_alpha_good ψ hr w hD hpM hp3) (ell_rpow_le hp hε)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (one_div_nonneg.mpr (by linarith))
    _ ≤ (3 / (p : ℝ)) * (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hpos]
      congr 2
      norm_num

def localEnvelope (M p : ℕ) : ℝ :=
  if p ∣ M then 2 else Real.exp (3 * (p : ℝ) ^ (-(3 / 2 : ℝ)))

theorem localEnvelope_nonneg (M p : ℕ) : 0 ≤ localEnvelope M p := by
  unfold localEnvelope
  split <;> positivity

theorem local_divisor_le {r M D p : ℕ} (ψ : DirichletCharacter ℂ r) (hr : 1 ≤ r)
    (w : ℝ) (hM : 2 ∣ M) (hD : D ∣ M) (hp : p.Prime) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (k : ℕ) :
    (weight (sparse (alpha M D ψ w)) (ε - 1) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
      (p ^ k) ≤ localEnvelope M p := by
  apply (sparse_divisor_pow_le _ _ hp k).trans
  by_cases hpM : p ∣ M
  · rw [localEnvelope, if_pos hpM]
    have hpow : ((p ^ ell p : ℕ) : ℝ) ^ (ε - 1) ≤ 1 := by
      apply (ell_rpow_le hp hε).trans
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by norm_num)
    have h := mul_le_one₀ (norm_alpha_bad (D := D) ψ hr w hpM)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpow
    linarith
  · rw [localEnvelope, if_neg hpM]
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hne : p ≠ 2 := fun h => hpM (h ▸ hM)
      omega
    calc
      _ ≤ 1 + 3 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        linarith [good_local_le ψ hr w hD hpM hp3 hp hε]
      _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (3 * (p : ℝ) ^ (-(3 / 2 : ℝ)))

def uniformConstant (M : ℕ) : ℝ :=
  (2 : ℝ) ^ M.primeFactors.card * Real.exp (3 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)))

theorem uniformConstant_pos (M : ℕ) : 0 < uniformConstant M := by unfold uniformConstant; positivity

theorem envelope_product_le {M : ℕ} (hM : M ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, localEnvelope M p ≤ uniformConstant M := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hbad : S.filter (fun p => p ∣ M) ⊆ M.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hS p (mem_filter.mp hp).1, (mem_filter.mp hp).2, hM⟩
  have hsum : ∑ p ∈ S.filter (fun p => ¬ p ∣ M), (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    hs.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hprod := prod_filter_mul_prod_filter_not S (fun p => p ∣ M) (localEnvelope M)
  rw [← hprod]
  have hleft : (∏ p ∈ S.filter (fun p => p ∣ M), localEnvelope M p) =
      (2 : ℝ) ^ (S.filter (fun p => p ∣ M)).card := by
    simp only [localEnvelope, prod_ite, filter_filter]
    simp
  have hright : (∏ p ∈ S.filter (fun p => ¬ p ∣ M), localEnvelope M p) =
      Real.exp (3 * ∑ p ∈ S.filter (fun p => ¬ p ∣ M), (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    calc
      _ = ∏ p ∈ S.filter (fun p => ¬ p ∣ M), Real.exp (3 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        apply prod_congr rfl
        intro p hp
        simp [localEnvelope, (mem_filter.mp hp).2]
      _ = _ := by rw [← Real.exp_sum, mul_sum]
  rw [hleft, hright, uniformConstant]
  apply mul_le_mul
  · exact pow_le_pow_right₀ (by norm_num) (card_le_card hbad)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by norm_num))
  · positivity
  · positivity

theorem outside_moment_le {r M D : ℕ} (ψ : DirichletCharacter ℂ r) (hr : 1 ≤ r)
    (w : ℝ) (hM0 : M ≠ 0) (hM : 2 ∣ M) (hD : D ∣ M) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (N : ℕ) :
    ∑ n ∈ Icc 1 N, weight (sparse (alpha M D ψ w)) (ε - 1) n ≤ uniformConstant M := by
  apply (truncated_le_divisors_factorial _ (weight_nonneg _ _) N).trans
  have hm := (weight_mult (sparse_mult (alpha M D ψ w)) (ε - 1)).mul
    (isMultiplicative_zeta.natCast (R := ℝ))
  rw [hm.multiplicative_factorization _ (Nat.factorial_ne_zero N)]
  change (∏ p ∈ N.factorial.primeFactors,
    (weight (sparse (alpha M D ψ w)) (ε - 1) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
      (p ^ N.factorial.factorization p)) ≤ _
  calc
    _ ≤ ∏ p ∈ N.factorial.primeFactors, localEnvelope M p := by
      apply prod_le_prod₀
      · intro p hp
        rw [coe_mul_zeta_apply]
        exact sum_nonneg (fun n hn => weight_nonneg _ _ _)
      · intro p hp
        exact local_divisor_le ψ hr w hM hD (Nat.prime_of_mem_primeFactors hp) hε _
    _ ≤ _ := envelope_product_le hM0 N.factorial.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)

end SqConv1436
