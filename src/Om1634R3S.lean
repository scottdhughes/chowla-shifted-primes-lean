import OmFinalPlan

/-!
# Proof of `OmFinalPlan.R3S`

`∑_{d ≤ M, d squarefull, d odd} W(d) d^{-19/20} ≤ S` for every `M`, with `W(d) = (3/2)^{Ω(d)} 2^{ω(d)}`.
Fresh namespace `Om1634R3S`; imports the frozen plan file only. No `--uses`.

Route: the pair route of n38 (the top-level audit's bracketed (R4) remark, repaired by a joint per-prime bound), not an
Euler product. Chosen because it needs only finite sums, one injection and two `p`-series from Mathlib
(`Real.summable_nat_rpow`); an Euler product would need the expansion of a product over primes as a sum over
integers, which is not in Mathlib in this form.
1. Joint local bound: for an odd prime `p` and `k ≥ 2`, `2 (3/2)^k ≤ h(p) (p^k)^{2/5}` with `h(3) = 2`,
 `h(5) = 3/2`, `h(p) = 1` otherwise (`(3/2)^5 ≤ 9 ≤ p^2`; `(9/4)^5 ≤ 3^4`, `3^5 ≤ 5^4`, `(9/2)^5 ≤ 7^4`).
 `W` is multiplicative on coprime arguments, so `W(d) ≤ (∏_{p ∣ d} h(p)) d^{2/5} ≤ 3 d^{2/5}` on odd squarefull
 `d ≥ 1`.
2. Every squarefull `d ≥ 1` is `a^2 b^3` with `a, b ≥ 1` (`d = c^2 s`, `s` squarefree, `s ∣ c`).
3. `W(d) d^{-19/20} ≤ 3 d^{-11/20} = 3 a^{-11/10} b^{-33/20}`; `d ↦ (a, b)` is injective into `[1, M]^2`, so the sum
 is at most `3 (∑' a^{-11/10}) (∑' b^{-33/20})`.
-/

namespace Om1634R3S

open Finset OmFinalPlan

/-! ## `W` is multiplicative -/

theorem W_one : W 1 = 1 := by simp [W]

theorem W_mul (x y : ℕ) (h : Nat.Coprime x y) : W (x * y) = W x * W y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · obtain rfl := (Nat.coprime_zero_left y).mp h
    simp [W_one]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · obtain rfl := (Nat.coprime_zero_right x).mp h
    simp [W_one]
  unfold W
  rw [ArithmeticFunction.cardFactors_mul hx.ne' hy.ne', ArithmeticFunction.cardDistinctFactors_mul h,
    pow_add, pow_add]
  ring

theorem W_prime_pow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) : W (p ^ k) = (3 / 2 : ℝ) ^ k * 2 := by
  unfold W
  rw [ArithmeticFunction.cardFactors_apply_prime_pow hp,
    ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp hk, pow_one]

theorem W_nonneg (d : ℕ) : 0 ≤ W d := by unfold W; positivity

/-! ## The joint local bound -/

/-- The local constant: `h 3 = 2`, `h 5 = 3/2`, `h p = 1` otherwise. -/
noncomputable def h (p : ℕ) : ℝ := if p = 3 then 2 else if p = 5 then 3 / 2 else 1

theorem one_le_h (p : ℕ) : 1 ≤ h p := by
  unfold h
  split_ifs <;> norm_num

theorem prod_h_le (S : Finset ℕ) : ∏ p ∈ S, h p ≤ 3 := by
  calc ∏ p ∈ S, h p ≤ ∏ p ∈ S ∪ {3, 5}, h p :=
        prod_le_prod_of_subset_of_one_le₀ subset_union_left (fun i _ => zero_le_one.trans (one_le_h i))
          (fun i _ _ => one_le_h i)
    _ = ∏ p ∈ ({3, 5} : Finset ℕ), h p := by
        symm
        apply Finset.prod_subset subset_union_right
        intro p _ hp
        simp only [mem_insert, mem_singleton, not_or] at hp
        simp [h, hp.1, hp.2]
    _ = 3 := by norm_num [h]

/-- `(p^k)^{2/5} = (p^{2/5})^k`. -/
theorem pow_rpow (p : ℝ) (hp : 0 ≤ p) (k : ℕ) :
    (p ^ k) ^ (2 / 5 : ℝ) = (p ^ (2 / 5 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp, ← Real.rpow_mul hp, mul_comm]

/-- `(p^{2/5})^5 = p^2`. -/
theorem rpow_pow_five (p : ℝ) (hp : 0 ≤ p) : (p ^ (2 / 5 : ℝ)) ^ 5 = p ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
  norm_num

theorem local_bound (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 2 ≤ k) :
    (3 / 2 : ℝ) ^ k * 2 ≤ h p * ((p : ℝ) ^ k) ^ (2 / 5 : ℝ) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hP : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  set t : ℝ := (p : ℝ) ^ (2 / 5 : ℝ) with ht_def
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have ht5 : t ^ 5 = (p : ℝ) ^ 2 := rpow_pow_five _ (by linarith)
  rw [pow_rpow _ (by linarith)]
  -- `3/2 ≤ t`
  have h1 : (3 / 2 : ℝ) ≤ t := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) ht0 (by norm_num : (5 : ℕ) ≠ 0), ht5]
    nlinarith
  -- `9/2 ≤ h p * t^2`
  have h2 : (9 / 2 : ℝ) ≤ h p * t ^ 2 := by
    have ht10 : (t ^ 2) ^ 5 = (p : ℝ) ^ 4 := by
      rw [← pow_mul, show 2 * 5 = 5 * 2 by rfl, pow_mul, ht5, ← pow_mul]
    have ht2 : 0 ≤ t ^ 2 := by positivity
    unfold h
    split_ifs with h3 h5
    · subst h3
      have : (9 / 4 : ℝ) ≤ t ^ 2 := by
        rw [← pow_le_pow_iff_left₀ (by norm_num) ht2 (by norm_num : (5 : ℕ) ≠ 0), ht10]
        norm_num
      linarith
    · subst h5
      have : (3 : ℝ) ≤ t ^ 2 := by
        rw [← pow_le_pow_iff_left₀ (by norm_num) ht2 (by norm_num : (5 : ℕ) ≠ 0), ht10]
        norm_num
      linarith
    · have hp7 : 7 ≤ p := by
        have : p ≠ 4 := fun h4 => by rw [h4] at hp; norm_num at hp
        have : p ≠ 6 := fun h6 => by rw [h6] at hp; norm_num at hp
        omega
      have hP7 : (7 : ℝ) ≤ p := by exact_mod_cast hp7
      have : (9 / 2 : ℝ) ≤ t ^ 2 := by
        rw [← pow_le_pow_iff_left₀ (by norm_num) ht2 (by norm_num : (5 : ℕ) ≠ 0), ht10]
        have : (7 : ℝ) ^ 4 ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hP7 4
        norm_num at this ⊢
        linarith
      linarith
  have hk' : k = (k - 2) + 2 := by omega
  rw [hk', pow_add, pow_add]
  have hA : (3 / 2 : ℝ) ^ (k - 2) ≤ t ^ (k - 2) := pow_le_pow_left₀ (by norm_num) h1 _
  have hB : (0 : ℝ) ≤ (3 / 2) ^ (k - 2) := by positivity
  calc (3 / 2 : ℝ) ^ (k - 2) * (3 / 2) ^ 2 * 2 = (3 / 2 : ℝ) ^ (k - 2) * (9 / 2) := by ring
    _ ≤ t ^ (k - 2) * (h p * t ^ 2) := mul_le_mul hA h2 (by norm_num) (pow_nonneg ht0 _)
    _ = h p * (t ^ (k - 2) * t ^ 2) := by ring

/-- `W(d) ≤ 3 d^{2/5}` for odd squarefull `d ≥ 1`. -/
theorem W_le (d : ℕ) (hd : 1 ≤ d) (hsq : IsSqfull d) (hodd : Odd d) :
    W d ≤ 3 * (d : ℝ) ^ (2 / 5 : ℝ) := by
  have hd0 : d ≠ 0 := by omega
  have hW : W d = ∏ p ∈ d.primeFactors, W (p ^ d.factorization p) := by
    rw [Nat.multiplicative_factorization W W_mul W_one hd0, Finsupp.prod, Nat.support_factorization]
  have hD : (d : ℝ) ^ (2 / 5 : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) ^ d.factorization p) ^ (2 / 5 : ℝ) := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
    rw [Nat.cast_finsuppProd, Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have hloc : ∀ p ∈ d.primeFactors,
      W (p ^ d.factorization p) ≤ h p * ((p : ℝ) ^ d.factorization p) ^ (2 / 5 : ℝ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
    have hk : 2 ≤ d.factorization p := (hpp.pow_dvd_iff_le_factorization hd0).mp (hsq p hp)
    rw [W_prime_pow p _ hpp (by omega)]
    exact local_bound p _ hpp hp2 hk
  rw [hW, hD]
  calc ∏ p ∈ d.primeFactors, W (p ^ d.factorization p)
      ≤ ∏ p ∈ d.primeFactors, (h p * ((p : ℝ) ^ d.factorization p) ^ (2 / 5 : ℝ)) :=
        Finset.prod_le_prod₀ (fun p _ => W_nonneg _) hloc
    _ = (∏ p ∈ d.primeFactors, h p) *
          ∏ p ∈ d.primeFactors, ((p : ℝ) ^ d.factorization p) ^ (2 / 5 : ℝ) := Finset.prod_mul_distrib
    _ ≤ 3 * ∏ p ∈ d.primeFactors, ((p : ℝ) ^ d.factorization p) ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right (prod_h_le _)
          (Finset.prod_nonneg (fun p _ => by positivity))

/-! ## Squarefull numbers are `a^2 b^3` -/

theorem exists_ab (d : ℕ) (hd : 1 ≤ d) (hsq : IsSqfull d) :
    ∃ ab : ℕ × ℕ, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ d = ab.1 ^ 2 * ab.2 ^ 3 := by
  obtain ⟨c, s, hcs, hs⟩ := exists_sq_mul_squarefree d
  have hd0 : d ≠ 0 := by omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hcs
    omega
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hcs
    omega
  have hsc : s ∣ c := by
    rw [← Nat.factorization_le_iff_dvd hs0 hc0]
    intro p
    have hs1 : s.factorization p ≤ 1 := Squarefree.natFactorization_le_one p hs
    by_cases hsp : s.factorization p = 0
    · rw [hsp]
      exact Nat.zero_le _
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors
        (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hsp)
      have hpd : p ∣ d := by
        rw [← hcs]
        exact Dvd.dvd.mul_left (Nat.dvd_of_factorization_pos hsp) _
      have h2 : 2 ≤ d.factorization p :=
        (hpp.pow_dvd_iff_le_factorization hd0).mp (hsq p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, hd0⟩))
      have hfd : d.factorization p = 2 * c.factorization p + s.factorization p := by
        rw [← hcs, Nat.factorization_mul (pow_ne_zero 2 hc0) hs0, Nat.factorization_pow]
        simp
      omega
  obtain ⟨a, rfl⟩ := hsc
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hc0
  refine ⟨(a, s), by simp; omega, by simp; omega, ?_⟩
  rw [← hcs]
  ring

/-! ## The sum -/

/-- The majorant on pairs. -/
noncomputable def g (ab : ℕ × ℕ) : ℝ :=
  3 * ((ab.1 : ℝ) ^ (-(11 / 10 : ℝ)) * (ab.2 : ℝ) ^ (-(33 / 20 : ℝ)))

theorem g_nonneg (ab : ℕ × ℕ) : 0 ≤ g ab := by
  unfold g
  have h1 : 0 ≤ (ab.1 : ℝ) ^ (-(11 / 10 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : 0 ≤ (ab.2 : ℝ) ^ (-(33 / 20 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  positivity

theorem term_le (d : ℕ) (hd : 1 ≤ d) (hsq : IsSqfull d) (hodd : Odd d) (ab : ℕ × ℕ)
    (hab : d = ab.1 ^ 2 * ab.2 ^ 3) :
    W d * (d : ℝ) ^ (-(19 / 20 : ℝ)) ≤ g ab := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : W d * (d : ℝ) ^ (-(19 / 20 : ℝ)) ≤ 3 * (d : ℝ) ^ (-(11 / 20 : ℝ)) := by
    calc W d * (d : ℝ) ^ (-(19 / 20 : ℝ))
        ≤ 3 * (d : ℝ) ^ (2 / 5 : ℝ) * (d : ℝ) ^ (-(19 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_right (W_le d hd hsq hodd) (Real.rpow_nonneg hdpos.le _)
      _ = 3 * (d : ℝ) ^ (-(11 / 20 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hdpos]
          norm_num
  have h2 : (d : ℝ) ^ (-(11 / 20 : ℝ)) =
      (ab.1 : ℝ) ^ (-(11 / 10 : ℝ)) * (ab.2 : ℝ) ^ (-(33 / 20 : ℝ)) := by
    rw [hab]
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_natCast (ab.1 : ℝ) 2, ← Real.rpow_natCast (ab.2 : ℝ) 3,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [h2] at h1
  exact h1

/-- `OmFinalPlan.R3S`, with `S = 3 (∑' n^{-11/10}) (∑' n^{-33/20})`. -/
theorem r3s : OmFinalPlan.R3S := by
  have hs1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(11 / 10 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ (-(33 / 20 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨3 * ((∑' n : ℕ, (n : ℝ) ^ (-(11 / 10 : ℝ))) * ∑' n : ℕ, (n : ℝ) ^ (-(33 / 20 : ℝ))), ?_⟩
  intro M
  set T := (Icc 1 M).filter (fun d : ℕ => IsSqfull d ∧ Odd d) with hT
  have hex : ∀ d ∈ T, ∃ ab : ℕ × ℕ, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ d = ab.1 ^ 2 * ab.2 ^ 3 := by
    intro d hd
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hd
    exact exists_ab d hd.1.1 hd.2.1
  choose! φ hφ using hex
  have hinj : Set.InjOn φ (T : Set ℕ) := by
    intro d hd d' hd' he
    rw [(hφ d hd).2.2, (hφ d' hd').2.2, he]
  have hsub : T.image φ ⊆ Icc 1 M ×ˢ Icc 1 M := by
    intro ab hab
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hab
    have hdM : d ≤ M := by
      have := hd
      rw [hT, Finset.mem_filter, Finset.mem_Icc] at this
      exact this.1.2
    obtain ⟨h1, h2, h3⟩ := hφ d hd
    have ha : (φ d).1 ≤ d := by
      calc (φ d).1 ≤ (φ d).1 ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ (φ d).1 ^ 2 * (φ d).2 ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        _ = d := h3.symm
    have hb : (φ d).2 ≤ d := by
      calc (φ d).2 ≤ (φ d).2 ^ 3 := Nat.le_self_pow (by norm_num) _
        _ ≤ (φ d).1 ^ 2 * (φ d).2 ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
        _ = d := h3.symm
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  calc ∑ d ∈ T, W d * (d : ℝ) ^ (-(19 / 20 : ℝ))
      ≤ ∑ d ∈ T, g (φ d) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd' := hd
        rw [hT, Finset.mem_filter, Finset.mem_Icc] at hd'
        exact term_le d hd'.1.1 hd'.2.1 hd'.2.2 (φ d) (hφ d hd).2.2
    _ = ∑ ab ∈ T.image φ, g ab := (Finset.sum_image hinj).symm
    _ ≤ ∑ ab ∈ Icc 1 M ×ˢ Icc 1 M, g ab :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ab _ _ => g_nonneg ab)
    _ = 3 * ((∑ a ∈ Icc 1 M, (a : ℝ) ^ (-(11 / 10 : ℝ))) *
          ∑ b ∈ Icc 1 M, (b : ℝ) ^ (-(33 / 20 : ℝ))) := by
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        rfl
    _ ≤ 3 * ((∑' n : ℕ, (n : ℝ) ^ (-(11 / 10 : ℝ))) * ∑' n : ℕ, (n : ℝ) ^ (-(33 / 20 : ℝ))) := by
        have e1 := hs1.sum_le_tsum (Icc 1 M) (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have e2 := hs2.sum_le_tsum (Icc 1 M) (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have p1 : 0 ≤ ∑ a ∈ Icc 1 M, (a : ℝ) ^ (-(11 / 10 : ℝ)) :=
          Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have p2 : 0 ≤ ∑ b ∈ Icc 1 M, (b : ℝ) ^ (-(33 / 20 : ℝ)) :=
          Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have := mul_le_mul e1 e2 p2 (p1.trans e1)
        linarith

end Om1634R3S
