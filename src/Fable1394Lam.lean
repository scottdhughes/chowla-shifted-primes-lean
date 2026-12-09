import SqTwistPlan

/-!
# (T1) `SqTwistPlan.LamIdentity` (node n26 of SqTwist), from the pins `Sq.MultPin` (n10)
# and `Sq.PowPin` (n13)

Route. Write `lam χ n = wt n * χ n * Λ n` (`wt` the real weight of the frozen definition). Since `χ` is
completely multiplicative, `χ d * χ m = χ n` on `n.divisorsAntidiagonal`, so the identity (v) is `χ n` times the
real identity `b n * log n = L n`, `L n = ∑_{d ∣ n} wt d * Λ d * b (n / d)`. That one is proved by
`Nat.recOnPosPrimePosCoprime`:
* `n = p ^ k`: the sum over the divisors `p ^ j`, `j ≤ k`, in closed form (two cases: `p ≢ 3 (4)`, all weights `1`;
 `p ≡ 3 (4)`, only even `j ≥ 1` with `k` even contribute, `k / 2` terms equal to `2 log p`);
* `n = a * b`, `a, b` coprime: `L (a b) = L a * b b + b a * L b`, because `L` only sees the prime-power divisors,
 and those of `a b` are those of `a` and those of `b` (Mathlib's `Nat.mul_divisors_filter_prime_pow`, the split
 used in Mathlib's proof of `vonMangoldt_sum`), and `b` is multiplicative on coprime arguments (`MultPin`);
 while `b (a b) log (a b) = b a log a * b b + b a * b b log b`.
Items (i)–(iv) are the values of `minFac`, `factorization` and `Λ` at prime powers and `‖χ n‖ ≤ 1`.
-/

namespace Fable1394Lam

open Finset ArithmeticFunction

/-- The real weight in the frozen definition of `SqTwistPlan.lam`. -/
noncomputable def wt (n : ℕ) : ℝ :=
  if n.minFac % 4 = 3 then (if Even (n.factorization n.minFac) then 2 else 0) else 1

theorem lam_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    SqTwistPlan.lam χ n = ((wt n : ℝ) : ℂ) * χ n * ((Λ n : ℝ) : ℂ) := rfl

theorem wt_nonneg (n : ℕ) : 0 ≤ wt n := by
  unfold wt; split_ifs <;> norm_num

theorem wt_le_two (n : ℕ) : wt n ≤ 2 := by
  unfold wt; split_ifs <;> norm_num

theorem wt_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    wt (p ^ k) = if p % 4 = 3 then (if Even k then 2 else 0) else 1 := by
  unfold wt
  rw [hp.pow_minFac hk, hp.factorization_pow, Finsupp.single_eq_same]

/-- The real coefficient `wt n * Λ n`. -/
noncomputable def lamR (n : ℕ) : ℝ := wt n * Λ n

theorem lamR_one : lamR 1 = 0 := by
  simp [lamR, vonMangoldt_apply_one]

theorem lamR_eq_zero_of_not {n : ℕ} (h : ¬ IsPrimePow n) : lamR n = 0 := by
  unfold lamR
  rw [vonMangoldt_eq_zero_iff.mpr h, mul_zero]

theorem lamR_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    lamR (p ^ k) = (if p % 4 = 3 then (if Even k then 2 else 0) else 1) * Real.log p := by
  unfold lamR
  rw [wt_prime_pow hp hk, vonMangoldt_apply_pow hk, vonMangoldt_apply_prime hp]

/-- The real convolution `L n = ∑_{d ∣ n} lamR d * b (n / d)`. -/
noncomputable def L (n : ℕ) : ℝ := ∑ d ∈ n.divisors, lamR d * Sq.b (n / d)

theorem L_eq_filter (n : ℕ) :
    L n = ∑ d ∈ n.divisors.filter IsPrimePow, lamR d * Sq.b (n / d) := by
  unfold L
  symm
  apply Finset.sum_filter_of_ne
  intro d _ hne
  by_contra h
  apply hne
  rw [lamR_eq_zero_of_not h, zero_mul]

/-- The coprime Leibniz rule for `L`. -/
theorem L_mul (hM : Sq.MultPin) {m n : ℕ} (hmn : m.Coprime n) :
    L (m * n) = L m * Sq.b n + Sq.b m * L n := by
  rw [L_eq_filter, Nat.mul_divisors_filter_prime_pow hmn, Finset.filter_union,
    Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hmn), L_eq_filter m, L_eq_filter n,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    rw [Nat.mul_div_right_comm hdm n, hM.2.1 _ _ (Nat.Coprime.coprime_div_left hmn hdm)]
    ring
  · apply Finset.sum_congr rfl
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    rw [Nat.mul_div_assoc m hdn, hM.2.1 _ _ (Nat.Coprime.coprime_div_right hmn hdn)]
    ring

/-- The local identity at a prime power. -/
theorem L_prime_pow (hP : Sq.PowPin) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    L (p ^ k) = Sq.b (p ^ k) * Real.log ((p ^ k : ℕ) : ℝ) := by
  have hp0 : 0 < p := hp.pos
  have hlog : Real.log ((p ^ k : ℕ) : ℝ) = k * Real.log p := by
    rw [Nat.cast_pow, Real.log_pow]
  unfold L
  rw [Nat.sum_divisors_prime_pow hp, hlog]
  by_cases h3 : p % 4 = 3
  · have key : ∀ j ∈ range (k + 1), lamR (p ^ j) * Sq.b (p ^ k / p ^ j) =
        if (j ≠ 0 ∧ 2 ∣ j) then (if Even k then 2 * Real.log p else 0) else 0 := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [Nat.pow_div hjk hp0, hP.2.2 p (k - j) hp h3]
      by_cases hj0 : j = 0
      · subst hj0
        simp [lamR_one]
      · rw [lamR_prime_pow hp hj0, if_pos h3]
        have hev : Even (k - j) ↔ (Even k ↔ Even j) := Nat.even_sub hjk
        by_cases hje : Even j
        · have h2j : 2 ∣ j := even_iff_two_dvd.mp hje
          have hc : (j ≠ 0 ∧ 2 ∣ j) := ⟨hj0, h2j⟩
          rw [if_pos hc, if_pos hje]
          by_cases hke : Even k
          · have hkj : Even (k - j) := hev.mpr (iff_of_true hke hje)
            rw [if_pos hkj, if_pos hke]
            ring
          · have hkj : ¬ Even (k - j) := fun h => hke ((hev.mp h).mpr hje)
            rw [if_neg hkj, if_neg hke]
            ring
        · have h2j : ¬ (j ≠ 0 ∧ 2 ∣ j) := fun h => hje (even_iff_two_dvd.mpr h.2)
          rw [if_neg h2j, if_neg hje]
          ring
    rw [Finset.sum_congr rfl key, ← Finset.sum_filter, Finset.sum_const]
    have hcard : ((range (k + 1)).filter (fun j => j ≠ 0 ∧ 2 ∣ j)).card = k / 2 :=
      Nat.card_multiples' k 2
    rw [hcard, hP.2.2 p k hp h3, nsmul_eq_mul]
    by_cases hke : Even k
    · obtain ⟨m, rfl⟩ := hke
      have hm : (m + m) / 2 = m := by omega
      rw [hm, if_pos ⟨m, rfl⟩, if_pos ⟨m, rfl⟩]
      push_cast
      ring
    · rw [if_neg hke, if_neg hke]
      ring
  · have h1 : p = 2 ∨ p % 4 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact Or.inl h
      · right; omega
    have hb1 : ∀ m, Sq.b (p ^ m) = 1 := by
      intro m
      rcases h1 with h | h
      · subst h; exact hP.1 m
      · exact hP.2.1 p m hp h
    rw [Finset.sum_range_succ', hb1 k, pow_zero, lamR_one, zero_mul, add_zero]
    have key : ∀ j ∈ range k, lamR (p ^ (j + 1)) * Sq.b (p ^ k / p ^ (j + 1)) = Real.log p := by
      intro j hj
      have hjk : j + 1 ≤ k := mem_range.mp hj
      rw [Nat.pow_div hjk hp0, hb1, lamR_prime_pow hp (Nat.succ_ne_zero j), if_neg h3]
      ring
    rw [Finset.sum_congr rfl key, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- The real identity `L n = b n * log n`, for every `n` (at `n = 0` both sides are `0`). -/
theorem L_eq (hM : Sq.MultPin) (hP : Sq.PowPin) (n : ℕ) :
    L n = Sq.b n * Real.log (n : ℝ) := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ n
  · intro p k hp _
    exact L_prime_pow hP hp k
  · simp [L]
  · simp [L, lamR_one]
  · intro a c ha hc hac iha ihc
    have ha0 : (a : ℝ) ≠ 0 := by
      have : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      exact this.ne'
    have hc0 : (c : ℝ) ≠ 0 := by
      have : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
      exact this.ne'
    rw [L_mul hM hac, iha, ihc, hM.2.1 a c hac, Nat.cast_mul, Real.log_mul ha0 hc0]
    ring

/-- `SqTwistPlan.LamIdentity` (T1), from the pins `Sq.MultPin` (n10) and `Sq.PowPin` (n13). -/
theorem lamIdentity (hM : Sq.MultPin) (hP : Sq.PowPin) : SqTwistPlan.LamIdentity := by
  intro q χ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (i) zero off prime powers
    intro n hn
    rw [lam_eq, vonMangoldt_eq_zero_iff.mpr hn]
    simp
  · -- (ii) `p = 2` or `p ≡ 1 (4)`
    intro p k hp hk h1
    have hk0 : k ≠ 0 := by omega
    have h3 : ¬ p % 4 = 3 := by
      rcases h1 with h | h
      · subst h; norm_num
      · omega
    rw [lam_eq, wt_prime_pow hp hk0, if_neg h3, vonMangoldt_apply_pow hk0,
      vonMangoldt_apply_prime hp, Nat.cast_pow, map_pow]
    push_cast
    ring
  · -- (iii) `p ≡ 3 (4)`
    intro p k hp hk h3
    have hk0 : k ≠ 0 := by omega
    rw [lam_eq, wt_prime_pow hp hk0, if_pos h3, vonMangoldt_apply_pow hk0,
      vonMangoldt_apply_prime hp, Nat.cast_pow, map_pow]
    by_cases hke : Even k
    · rw [if_pos hke, if_pos hke]
      push_cast
      ring
    · rw [if_neg hke, if_neg hke]
      push_cast
      ring
  · -- (iv) `‖lam χ n‖ ≤ 2 Λ n`
    intro n
    rw [lam_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (wt_nonneg n), abs_of_nonneg vonMangoldt_nonneg]
    have h1 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have h2 : wt n ≤ 2 := wt_le_two n
    have h4 : 0 ≤ Λ n := vonMangoldt_nonneg
    have h5 : wt n * ‖χ (n : ZMod q)‖ ≤ 2 * 1 :=
      mul_le_mul h2 h1 (norm_nonneg _) (by norm_num)
    calc wt n * ‖χ (n : ZMod q)‖ * Λ n ≤ 2 * 1 * Λ n :=
          mul_le_mul h5 le_rfl h4 (by norm_num)
      _ = 2 * Λ n := by ring
  · -- (v) the identity
    intro n _
    have hconv : ∑ z ∈ n.divisorsAntidiagonal,
        SqTwistPlan.lam χ z.1 * (((Sq.b z.2 : ℝ) : ℂ) * χ z.2) =
          ∑ z ∈ n.divisorsAntidiagonal, ((lamR z.1 * Sq.b z.2 : ℝ) : ℂ) * χ n := by
      apply Finset.sum_congr rfl
      intro z hz
      have hz' : z.1 * z.2 = n := (Nat.mem_divisorsAntidiagonal.mp hz).1
      rw [lam_eq, ← hz', Nat.cast_mul, map_mul]
      simp only [lamR]
      push_cast
      ring
    have e : ∑ z ∈ n.divisorsAntidiagonal, lamR z.1 * Sq.b z.2 = L n :=
      Nat.sum_divisorsAntidiagonal (fun d m => lamR d * Sq.b m)
    have e2 : ∑ z ∈ n.divisorsAntidiagonal, ((lamR z.1 * Sq.b z.2 : ℝ) : ℂ) = ((L n : ℝ) : ℂ) := by
      rw [← e, Complex.ofReal_sum]
    rw [hconv, ← Finset.sum_mul, e2, L_eq hM hP n]
    push_cast
    ring

end Fable1394Lam
