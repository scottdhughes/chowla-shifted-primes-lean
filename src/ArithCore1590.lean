import OmegaSDPlan

namespace OmegaSD1590

open Finset OmegaSD OmegaSDPlan

theorem dz_eq_prod {z : ℂ} {n : ℕ} (hn : n ≠ 0) :
    dz z n = n.factorization.prod fun _ k => dzPP z k := by
  simp [dz, hn, Finsupp.prod, Nat.support_factorization]

@[simp] theorem dz_one (z : ℂ) : dz z 1 = 1 := by simp [dz]
@[simp] theorem dz_zero (z : ℂ) : dz z 0 = 0 := by simp [dz]
@[simp] theorem dzPP_zero_index (z : ℂ) : dzPP z 0 = 1 := by simp [dzPP]
@[simp] theorem dzPP_one_index (z : ℂ) : dzPP z 1 = z := by simp [dzPP]

theorem dz_mul (z : ℂ) (m n : ℕ) (h : m.Coprime n) :
    dz z (m * n) = dz z m * dz z n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [dz_eq_prod (Nat.mul_ne_zero hm hn), dz_eq_prod hm, dz_eq_prod hn,
    Nat.factorization_mul_of_coprime h]
  apply Finsupp.prod_add_index_of_disjoint
  simpa [Nat.support_factorization] using h.disjoint_primeFactors

theorem dz_prime_pow (z : ℂ) {p j : ℕ} (hp : p.Prime) :
    dz z (p ^ j) = dzPP z j := by
  rw [dz_eq_prod (pow_ne_zero j hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index]
  simp

noncomputable def dzAF (z : ℂ) : ArithmeticFunction ℂ := ⟨dz z, dz_zero z⟩
@[simp] theorem dzAF_apply (z : ℂ) (n : ℕ) : dzAF z n = dz z n := rfl

theorem dzAF_multiplicative (z : ℂ) : (dzAF z).IsMultiplicative :=
  ⟨dz_one z, fun h => dz_mul z _ _ h⟩

theorem dzPP_eq_multichoose (z : ℂ) (j : ℕ) : dzPP z j = Ring.multichoose z j := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer z j
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))).mpr
  exact h.symm.trans (mul_comm _ _)

theorem choose_neg_eq (z : ℂ) (j : ℕ) :
    Ring.choose (-z) j = (-1 : ℂ) ^ j * dzPP z j := by
  rw [dzPP_eq_multichoose, Ring.choose_neg', Units.smul_def]
  simp only [zsmul_eq_mul, Int.cast_negOnePow_natCast]

theorem convolution_prime_pow (f g : ArithmeticFunction ℂ) {p : ℕ}
    (hp : p.Prime) (j : ℕ) :
    (f * g) (p ^ j) = ∑ i ∈ range (j + 1), f (p ^ i) * g (p ^ (j - i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i k => f i * g k), Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro i hi
  rw [Nat.pow_div (by have := mem_range.mp hi; omega : i ≤ j) hp.pos]

theorem hw_mul (w : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : m.Coprime n) : hw w (m * n) = hw w m * hw w n := by
  unfold hw
  rw [Nat.primeFactors_mul hm hn, filter_union, prod_union]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) hc.disjoint_primeFactors

noncomputable def aAF (w : ℝ) (z : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if Odd n then (hw w n : ℂ) * z ^ ArithmeticFunction.cardFactors n else 0,
    by simp⟩

@[simp] theorem aAF_apply (w : ℝ) (z : ℂ) (n : ℕ) :
    aAF w z n = if Odd n then (hw w n : ℂ) * z ^ ArithmeticFunction.cardFactors n else 0 := rfl

@[simp] theorem aAF_one (w : ℝ) (z : ℂ) : aAF w z 1 = 1 := by
  simp [aAF_apply, hw]

noncomputable def bAF (w : ℝ) (z : ℂ) : ArithmeticFunction ℂ := aAF w z * dzAF (-z)

theorem bAF_explicit (w : ℝ) (z : ℂ) (n : ℕ) :
    bAF w z n = ∑ d ∈ n.divisors,
      (if Odd d then (hw w d : ℂ) * z ^ ArithmeticFunction.cardFactors d else 0) *
        dz (-z) (n / d) := by
  rw [bAF, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i k => aAF w z i * dzAF (-z) k)]
  rfl

noncomputable def eps (w : ℝ) (q : ℕ) : ℝ :=
  if (q : ℝ) ≤ w then 1 / ((q : ℝ) - 2) else 0

theorem hw_prime_pow (w : ℝ) {q j : ℕ} (hq : q.Prime) (ho : 2 < q) :
    hw w (q ^ j) = if j = 0 then 1 else 1 + eps w q := by
  by_cases hj : j = 0
  · subst j; simp [hw]
  rw [if_neg hj]
  unfold hw eps
  rw [Nat.primeFactors_prime_pow hj hq]
  by_cases hqw : (q : ℝ) ≤ w
  · simp only [filter_singleton, ho, hqw, and_self, ite_true, prod_singleton]
    have hqr : (2 : ℝ) < q := by exact_mod_cast ho
    have hq2 : (q : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    <;> ring
  · simp [filter_singleton, ho, hqw]

theorem aAF_odd_prime_pow (w : ℝ) (z : ℂ) {q j : ℕ} (hq : q.Prime) (ho : 2 < q) :
    aAF w z (q ^ j) = (hw w (q ^ j) : ℂ) * z ^ j := by
  rw [aAF_apply, if_pos ((hq.odd_of_ne_two (by omega)).pow),
    ArithmeticFunction.cardFactors_apply_prime_pow hq]

theorem aAF_two_pow (w : ℝ) (z : ℂ) (j : ℕ) :
    aAF w z (2 ^ j) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst j; rw [pow_zero, aAF_one, if_pos rfl]
  · simp [aAF_apply, Nat.odd_pow_iff hj, hj]


theorem convAF (f g : ArithmeticFunction ℂ) (n : ℕ) :
    conv f g n = (f * g) n := rfl

theorem aAF_plan (w : ℝ) (z : ℂ) (n : ℕ) :
    aAF w z n = aw w n * z ^ ArithmeticFunction.cardFactors n := by
  simp only [aAF_apply, aw]
  split_ifs <;> simp

theorem bwz_eq_bAF (w : ℝ) (z : ℂ) : bwz w z = bAF w z := by
  funext n
  unfold bwz conv
  simp only [← aAF_plan, ← dzAF_apply, ← ArithmeticFunction.mul_apply]
  rfl

end OmegaSD1590
