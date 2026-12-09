import OmModelPlan

/-!
# Local Lean prework: a proof of the DRAFT statement `OmPlan.OmConvSplit`

(C3b) of node n27, plan file `OmModelPlan.lean` (draft, NOT frozen). NOT a gate submission.

Proof. `f0 = z^Ω ψ`. For `h ≥ 1` write `h = bb h * co h` (the `BB`-part and the rest).
`c(d) = f0(d) · α(bb d) · β(co d)` with `α = μ ⋆ u1` (on all of ℕ) and `β = Gq ⋆ μ`,
`Gq(n) = ∏_{p ∣ n} Q(p)`, `Q(p) = 1` (p ∈ BB), `0` (p ∣ D), `(p-1)/(p-2)` (p ≤ w, p ∤ 4r), `1` otherwise.
* identity: `f0(d) f0(h/d) = f0(h)`; the divisors of `h` split as pairs of divisors of `bb h` and `co h`;
 Möbius inversion on each factor gives `u1(bb h) · Gq(co h)`, which is the summand of the statement.
* moment: `‖α(m)‖ ≤ τ(m)`; `β` is multiplicative with `β(p) = Q(p) - 1`, `β(p^k) = 0` (k ≥ 2), so it lives on
 products of distinct primes of the finite set `P0` of primes with `Q(p) ≠ 1`; `‖Q(p) - 1‖ ≤ 3/p`; the map
 `d ↦ (bb d, co d)` is injective; `∑_{t} ‖β t‖ t^{ε-1} ≤ ∏_{p ∈ P0} (1 + 3 p^{-3/2}) ≤ exp(3 ∑ n^{-3/2})`.
`C1 = exp(3 ∑' n, n^{-3/2})`, absolute.
-/

set_option linter.deprecated false
set_option linter.unusedVariables false

namespace ConvSplit1603

open Finset ArithmeticFunction

/-! ## 1. The `BB`-part and the coprime part -/

/-- the `BB`-part of `h` (the expression of the statement). -/
noncomputable def bb (BB : Finset ℕ) (h : ℕ) : ℕ :=
  ∏ p ∈ h.primeFactors.filter (fun p : ℕ => p ∈ BB), p ^ h.factorization p

/-- the part of `h` coprime to the primes of `BB`. -/
noncomputable def co (BB : Finset ℕ) (h : ℕ) : ℕ :=
  ∏ p ∈ h.primeFactors.filter (fun p : ℕ => p ∉ BB), p ^ h.factorization p

theorem bb_ne_zero (BB : Finset ℕ) (h : ℕ) : bb BB h ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).ne_zero)

theorem co_ne_zero (BB : Finset ℕ) (h : ℕ) : co BB h ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).ne_zero)

theorem fact_eq_zero_of_not_mem {h q : ℕ} (hq : q ∉ h.primeFactors) : h.factorization q = 0 := by
  rw [← Nat.support_factorization] at hq
  exact Finsupp.notMem_support_iff.1 hq

/-- the factorization of a product of prime powers over a set of prime factors of `h`. -/
theorem fact_prod_filter (P : ℕ → Prop) [DecidablePred P] (h q : ℕ) :
    (∏ p ∈ h.primeFactors.filter P, p ^ h.factorization p).factorization q =
      if P q then h.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).ne_zero)]
  rw [Finset.sum_apply']
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)])]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  by_cases hq : P q
  · rw [if_pos hq]
    by_cases hq' : q ∈ h.primeFactors
    · rw [if_pos (Finset.mem_filter.2 ⟨hq', hq⟩)]
    · rw [if_neg (fun hm => hq' (Finset.mem_filter.1 hm).1), fact_eq_zero_of_not_mem hq']
  · rw [if_neg hq, if_neg (fun hm => hq (Finset.mem_filter.1 hm).2)]

theorem fact_bb (BB : Finset ℕ) (h q : ℕ) :
    (bb BB h).factorization q = if q ∈ BB then h.factorization q else 0 :=
  fact_prod_filter (fun p : ℕ => p ∈ BB) h q

theorem fact_co (BB : Finset ℕ) (h q : ℕ) :
    (co BB h).factorization q = if q ∉ BB then h.factorization q else 0 :=
  fact_prod_filter (fun p : ℕ => p ∉ BB) h q

theorem bb_mul_co (BB : Finset ℕ) {h : ℕ} (hh : h ≠ 0) : bb BB h * co BB h = h := by
  apply Nat.eq_of_factorization_eq (mul_ne_zero (bb_ne_zero BB h) (co_ne_zero BB h)) hh
  intro q
  rw [Nat.factorization_mul (bb_ne_zero BB h) (co_ne_zero BB h), Finsupp.add_apply, fact_bb, fact_co]
  by_cases hq : q ∈ BB
  · rw [if_pos hq, if_neg (not_not.2 hq), add_zero]
  · rw [if_neg hq, if_pos hq, zero_add]

theorem mem_of_mem_pf_bb (BB : Finset ℕ) {h p : ℕ} (hp : p ∈ (bb BB h).primeFactors) : p ∈ BB := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, fact_bb] at hp
  by_contra hc
  exact hp (if_neg hc)

theorem not_mem_of_mem_pf_co (BB : Finset ℕ) {h p : ℕ} (hp : p ∈ (co BB h).primeFactors) : p ∉ BB := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, fact_co] at hp
  intro hc
  exact hp (if_neg (not_not.2 hc))

theorem primeFactors_co (BB : Finset ℕ) (h : ℕ) :
    (co BB h).primeFactors = h.primeFactors.filter (fun p : ℕ => p ∉ BB) := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, fact_co, Finset.mem_filter,
    ← Nat.support_factorization, Finsupp.mem_support_iff]
  by_cases hq : q ∉ BB
  · rw [if_pos hq]; exact ⟨fun h1 => ⟨h1, hq⟩, fun h1 => h1.1⟩
  · rw [if_neg hq]; exact ⟨fun h1 => absurd rfl h1, fun h1 => absurd h1.2 hq⟩

theorem bb_dvd_bb (BB : Finset ℕ) {d h : ℕ} (hd : d ≠ 0) (hh : h ≠ 0) (hdh : d ∣ h) :
    bb BB d ∣ bb BB h := by
  rw [← Nat.factorization_le_iff_dvd (bb_ne_zero BB d) (bb_ne_zero BB h), Finsupp.le_def]
  have hle := (Nat.factorization_le_iff_dvd hd hh).2 hdh
  rw [Finsupp.le_def] at hle
  intro q
  rw [fact_bb, fact_bb]
  by_cases hq : q ∈ BB
  · rw [if_pos hq, if_pos hq]; exact hle q
  · rw [if_neg hq, if_neg hq]

theorem co_dvd_co (BB : Finset ℕ) {d h : ℕ} (hd : d ≠ 0) (hh : h ≠ 0) (hdh : d ∣ h) :
    co BB d ∣ co BB h := by
  rw [← Nat.factorization_le_iff_dvd (co_ne_zero BB d) (co_ne_zero BB h), Finsupp.le_def]
  have hle := (Nat.factorization_le_iff_dvd hd hh).2 hdh
  rw [Finsupp.le_def] at hle
  intro q
  rw [fact_co, fact_co]
  by_cases hq : q ∉ BB
  · rw [if_pos hq, if_pos hq]; exact hle q
  · rw [if_neg hq, if_neg hq]

theorem bb_dvd_self (BB : Finset ℕ) {h : ℕ} (hh : h ≠ 0) : bb BB h ∣ h :=
  ⟨co BB h, (bb_mul_co BB hh).symm⟩

/-- uniqueness of the splitting. -/
theorem bb_co_unique (BB : Finset ℕ) {m t : ℕ} (hm : m ≠ 0) (ht : t ≠ 0)
    (hmB : ∀ p ∈ m.primeFactors, p ∈ BB) (htB : ∀ p ∈ t.primeFactors, p ∉ BB) :
    bb BB (m * t) = m ∧ co BB (m * t) = t := by
  have hmq : ∀ q, q ∉ BB → m.factorization q = 0 := fun q hq =>
    fact_eq_zero_of_not_mem (fun hm' => hq (hmB q hm'))
  have htq : ∀ q, q ∈ BB → t.factorization q = 0 := fun q hq =>
    fact_eq_zero_of_not_mem (fun ht' => htB q ht' hq)
  constructor
  · apply Nat.eq_of_factorization_eq (bb_ne_zero BB _) hm
    intro q
    rw [fact_bb, Nat.factorization_mul hm ht, Finsupp.add_apply]
    by_cases hq : q ∈ BB
    · rw [if_pos hq, htq q hq, add_zero]
    · rw [if_neg hq, hmq q hq]
  · apply Nat.eq_of_factorization_eq (co_ne_zero BB _) ht
    intro q
    rw [fact_co, Nat.factorization_mul hm ht, Finsupp.add_apply]
    by_cases hq : q ∉ BB
    · rw [if_pos hq, hmq q hq, zero_add]
    · rw [if_neg hq, htq q (not_not.1 hq)]

/-- the divisors of `h` split as pairs (divisor of `bb h`, divisor of `co h`). -/
theorem sum_divisors_split (BB : Finset ℕ) {h : ℕ} (hh : h ≠ 0) (F : ℕ → ℕ → ℂ) :
    ∑ d ∈ h.divisors, F (bb BB d) (co BB d) =
      ∑ x ∈ (bb BB h).divisors ×ˢ (co BB h).divisors, F x.1 x.2 := by
  apply Finset.sum_nbij' (fun d => (bb BB d, co BB d)) (fun x => x.1 * x.2)
  · intro d hd
    have hdh := (Nat.mem_divisors.1 hd).1
    have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨bb_dvd_bb BB hd0 hh hdh, bb_ne_zero BB h⟩, ⟨co_dvd_co BB hd0 hh hdh, co_ne_zero BB h⟩⟩
  · intro x hx
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx
    rw [Nat.mem_divisors]
    refine ⟨?_, hh⟩
    calc x.1 * x.2 ∣ bb BB h * co BB h := Nat.mul_dvd_mul hx.1.1 hx.2.1
      _ = h := bb_mul_co BB hh
  · intro d hd
    exact bb_mul_co BB (Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd))
  · intro x hx
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx
    have hm0 : x.1 ≠ 0 := fun h0 => bb_ne_zero BB h (Nat.eq_zero_of_zero_dvd (h0 ▸ hx.1.1))
    have ht0 : x.2 ≠ 0 := fun h0 => co_ne_zero BB h (Nat.eq_zero_of_zero_dvd (h0 ▸ hx.2.1))
    have hu := bb_co_unique BB hm0 ht0
      (fun p hp => mem_of_mem_pf_bb BB (Nat.primeFactors_mono hx.1.1 (bb_ne_zero BB h) hp))
      (fun p hp => not_mem_of_mem_pf_co BB (Nat.primeFactors_mono hx.2.1 (co_ne_zero BB h) hp))
    simp only [hu.1, hu.2]
  · intro d _
    rfl

/-! ## 2. The local factor `Q`, `Gq = ∏_{p ∣ n} Q p`, `β = Gq ⋆ μ`, and `α = μ ⋆ u1` -/

/-- the local factor at a prime `p` of the summand `g` (on the part of `h` coprime to `BB`). -/
noncomputable def Q (BB : Finset ℕ) (D r : ℕ) (w : ℝ) (p : ℕ) : ℂ :=
  if p ∈ BB then 1 else if p ∣ D then 0 else
    if (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r then ((((p : ℝ) - 1) / ((p : ℝ) - 2) : ℝ) : ℂ) else 1

noncomputable def Gq (BB : Finset ℕ) (D r : ℕ) (w : ℝ) : ArithmeticFunction ℂ :=
  prodPrimeFactors (Q BB D r w)

noncomputable def bet (BB : Finset ℕ) (D r : ℕ) (w : ℝ) : ArithmeticFunction ℂ :=
  Gq BB D r w * (moebius : ArithmeticFunction ℂ)

theorem Gq_apply (BB : Finset ℕ) (D r : ℕ) (w : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Gq BB D r w n = ∏ p ∈ n.primeFactors, Q BB D r w p :=
  prodPrimeFactors_apply hn

theorem Gq_one (BB : Finset ℕ) (D r : ℕ) (w : ℝ) : Gq BB D r w 1 = 1 := by
  rw [Gq_apply BB D r w one_ne_zero, Nat.primeFactors_one, Finset.prod_empty]

theorem Gq_prime_pow (BB : Finset ℕ) (D r : ℕ) (w : ℝ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    Gq BB D r w (p ^ k) = Q BB D r w p := by
  rw [Gq_apply BB D r w (pow_ne_zero k hp.ne_zero), Nat.primeFactors_prime_pow hk hp,
    Finset.prod_singleton]

theorem sum_bet (BB : Finset ℕ) (D r : ℕ) (w : ℝ) (n : ℕ) :
    ∑ t ∈ n.divisors, bet BB D r w t = Gq BB D r w n := by
  rw [← coe_mul_zeta_apply]
  unfold bet
  rw [mul_assoc, coe_moebius_mul_coe_zeta, mul_one]

theorem bet_mult (BB : Finset ℕ) (D r : ℕ) (w : ℝ) : (bet BB D r w).IsMultiplicative :=
  IsMultiplicative.mul (IsMultiplicative.prodPrimeFactors _) isMultiplicative_moebius.intCast

theorem bet_prime_pow_succ (BB : Finset ℕ) (D r : ℕ) (w : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    bet BB D r w (p ^ (k + 1)) = Gq BB D r w (p ^ (k + 1)) - Gq BB D r w (p ^ k) := by
  have h1 := sum_bet BB D r w (p ^ (k + 1))
  have h2 := sum_bet BB D r w (p ^ k)
  rw [Nat.sum_divisors_prime_pow hp] at h1 h2
  rw [Finset.sum_range_succ, h2] at h1
  rw [← h1]
  ring

theorem bet_prime (BB : Finset ℕ) (D r : ℕ) (w : ℝ) {p : ℕ} (hp : p.Prime) :
    bet BB D r w p = Q BB D r w p - 1 := by
  have h := bet_prime_pow_succ BB D r w hp 0
  rw [zero_add, pow_zero, Gq_one, Gq_prime_pow BB D r w hp one_ne_zero, pow_one] at h
  exact h

theorem bet_prime_pow_two (BB : Finset ℕ) (D r : ℕ) (w : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    bet BB D r w (p ^ (k + 2)) = 0 := by
  rw [bet_prime_pow_succ BB D r w hp (k + 1), Gq_prime_pow BB D r w hp (by omega),
    Gq_prime_pow BB D r w hp (by omega), sub_self]

theorem bet_prod_primes (BB : Finset ℕ) (D r : ℕ) (w : ℝ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    bet BB D r w (∏ p ∈ s, p) = ∏ p ∈ s, (Q BB D r w p - 1) := by
  rw [IsMultiplicative.map_prod_of_prime (bet_mult BB D r w) s hs]
  exact Finset.prod_congr rfl (fun p hp => bet_prime BB D r w (hs p hp))

/-- `β t ≠ 0` forces `t` to be a product of distinct primes `p` with `Q p ≠ 1`. -/
theorem bet_support (BB : Finset ℕ) (D r : ℕ) (w : ℝ) {t : ℕ} (ht : t ≠ 0)
    (hb : bet BB D r w t ≠ 0) :
    t = ∏ p ∈ t.primeFactors, p ∧ ∀ p ∈ t.primeFactors, Q BB D r w p ≠ 1 := by
  rw [IsMultiplicative.multiplicative_factorization _ (bet_mult BB D r w) ht,
    Nat.prod_factorization_eq_prod_primeFactors] at hb
  have hone : ∀ p ∈ t.primeFactors, t.factorization p = 1 ∧ Q BB D r w p ≠ 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hne := Finset.prod_ne_zero_iff.1 hb p hp
    have hk : t.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
    obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hk'] at hne
    cases k with
    | zero =>
      refine ⟨hk', fun hQ => hne ?_⟩
      rw [Nat.succ_eq_add_one, zero_add, pow_one, bet_prime BB D r w hpp, hQ, sub_self]
    | succ k =>
      exact absurd (bet_prime_pow_two BB D r w hpp k) hne
  refine ⟨?_, fun p hp => (hone p hp).2⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ht]
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  exact Finset.prod_congr rfl (fun p hp => by rw [(hone p hp).1, pow_one])

/-- `α = μ ⋆ u1` (on all of ℕ; only its values on divisors of `bb h` are used). -/
noncomputable def alp (u1 : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ x ∈ m.divisorsAntidiagonal, ((moebius x.1 : ℤ) : ℂ) * u1 x.2

theorem sum_alp (u1 : ℕ → ℂ) {m : ℕ} (hm : 0 < m) : ∑ d ∈ m.divisors, alp u1 d = u1 m :=
  (sum_eq_iff_sum_mul_moebius_eq.2 (fun n _ => rfl)) m hm

theorem norm_alp_le (u1 : ℕ → ℂ) (hu1 : ∀ m : ℕ, ‖u1 m‖ ≤ 1) (m : ℕ) :
    ‖alp u1 m‖ ≤ (m.divisors.card : ℝ) := by
  unfold alp
  rw [Nat.sum_divisorsAntidiagonal (fun a b => ((moebius a : ℤ) : ℂ) * u1 b)]
  calc ‖∑ i ∈ m.divisors, ((moebius i : ℤ) : ℂ) * u1 (m / i)‖
      ≤ ∑ i ∈ m.divisors, ‖((moebius i : ℤ) : ℂ) * u1 (m / i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ m.divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        have h1 : ‖((moebius i : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast abs_moebius_le_one
        calc ‖((moebius i : ℤ) : ℂ)‖ * ‖u1 (m / i)‖ ≤ 1 * 1 :=
              mul_le_mul h1 (hu1 _) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (m.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ## 3. Size of the local factors and the product bound -/

theorem M0_eq : Cof2Plan.M0 1 2 = 4 := rfl

theorem prime_dvd_four {p : ℕ} (hp : p.Prime) (h : p ∣ 4) : p = 2 := by
  have h' : p ∣ 2 ^ 2 := by norm_num; exact h
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h')

theorem norm_Q_sub_one_le (BB : Finset ℕ) {D : ℕ} (hD : D ∣ 4) (r : ℕ) (w : ℝ) {p : ℕ}
    (hp : p.Prime) : ‖Q BB D r w p - 1‖ ≤ 3 / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold Q
  by_cases h1 : p ∈ BB
  · rw [if_pos h1, sub_self, norm_zero]; positivity
  rw [if_neg h1]
  by_cases h2 : p ∣ D
  · rw [if_pos h2, zero_sub, norm_neg, norm_one]
    have hp2 : p = 2 := prime_dvd_four hp (dvd_trans h2 hD)
    rw [hp2]; norm_num
  rw [if_neg h2]
  by_cases h3 : (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r
  · rw [if_pos h3]
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact h3.2 (dvd_mul_of_dvd_left (by rw [M0_eq]; norm_num) r)
    have hp3 : (3 : ℝ) ≤ p := by
      have := hp.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    have hne : (p : ℝ) - 2 ≠ 0 := by linarith
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hq : ((p : ℝ) - 1) / ((p : ℝ) - 2) - 1 = 1 / ((p : ℝ) - 2) := by
      rw [div_sub_one hne]; ring
    rw [hq, abs_of_pos (div_pos one_pos (by linarith)), div_le_div_iff₀ (by linarith) hp0]
    linarith
  · rw [if_neg h3, sub_self, norm_zero]; positivity

theorem term_le (BB : Finset ℕ) {D : ℕ} (hD : D ∣ 4) (r : ℕ) (w : ℝ) {p : ℕ} (hp : p.Prime)
    {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ‖Q BB D r w p - 1‖ * (p : ℝ) ^ (ε - 1) ≤ 3 * (p : ℝ) ^ (-3 / 2 : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  calc ‖Q BB D r w p - 1‖ * (p : ℝ) ^ (ε - 1) ≤ (3 / (p : ℝ)) * (p : ℝ) ^ (-1 / 2 : ℝ) := by
        apply mul_le_mul (norm_Q_sub_one_le BB hD r w hp)
          (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (Real.rpow_nonneg hp0.le _)
          (by positivity)
    _ = 3 * (p : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [show (-3 / 2 : ℝ) = -1 + (-1 / 2) by norm_num, Real.rpow_add hp0, Real.rpow_neg_one]
        ring

/-- the absolute constant. -/
noncomputable def C1 : ℝ := Real.exp (3 * ∑' n : ℕ, (n : ℝ) ^ (-3 / 2 : ℝ))

theorem sum_S_le (BB : Finset ℕ) {D : ℕ} (hD : D ∣ 4) (r : ℕ) (w : ℝ) (P0 : Finset ℕ)
    (hP0 : ∀ p ∈ P0, p.Prime) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ∑ t ∈ P0.powerset.image (fun s : Finset ℕ => ∏ p ∈ s, p),
      ‖bet BB D r w t‖ * (t : ℝ) ^ (ε - 1) ≤ C1 := by
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P0.powerset : Set (Finset ℕ)) := by
    intro s1 hs1 s2 hs2 heq
    have h1 : ∀ p ∈ s1, p.Prime := fun p hp => hP0 p (Finset.mem_powerset.1 hs1 hp)
    have h2 : ∀ p ∈ s2, p.Prime := fun p hp => hP0 p (Finset.mem_powerset.1 hs2 hp)
    rw [← Nat.primeFactors_prod h1, ← Nat.primeFactors_prod h2]
    exact congrArg Nat.primeFactors heq
  have hterm : ∀ s ∈ P0.powerset,
      ‖bet BB D r w (∏ p ∈ s, p)‖ * ((∏ p ∈ s, p : ℕ) : ℝ) ^ (ε - 1) =
        ∏ p ∈ s, (‖Q BB D r w p - 1‖ * (p : ℝ) ^ (ε - 1)) := by
    intro s hs
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hP0 p (Finset.mem_powerset.1 hs hp)
    rw [bet_prod_primes BB D r w s hsP, norm_prod, Nat.cast_prod,
      ← Real.finsetProd_rpow s _ (fun p _ => Nat.cast_nonneg p), ← Finset.prod_mul_distrib]
  calc ∑ t ∈ P0.powerset.image (fun s : Finset ℕ => ∏ p ∈ s, p), ‖bet BB D r w t‖ * (t : ℝ) ^ (ε - 1)
      = ∑ s ∈ P0.powerset, ‖bet BB D r w (∏ p ∈ s, p)‖ * ((∏ p ∈ s, p : ℕ) : ℝ) ^ (ε - 1) :=
        Finset.sum_image hinj
    _ = ∑ s ∈ P0.powerset, ∏ p ∈ s, (‖Q BB D r w p - 1‖ * (p : ℝ) ^ (ε - 1)) :=
        Finset.sum_congr rfl hterm
    _ = ∏ p ∈ P0, (1 + ‖Q BB D r w p - 1‖ * (p : ℝ) ^ (ε - 1)) := (Finset.prod_one_add P0).symm
    _ ≤ ∏ p ∈ P0, Real.exp (3 * (p : ℝ) ^ (-3 / 2 : ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro p _; positivity
        · intro p hp
          have h1 := term_le BB hD r w (hP0 p hp) hε
          have h2 := Real.add_one_le_exp (3 * (p : ℝ) ^ (-3 / 2 : ℝ))
          linarith
    _ = Real.exp (3 * ∑ p ∈ P0, (p : ℝ) ^ (-3 / 2 : ℝ)) := by
        rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ C1 := by
        unfold C1
        apply Real.exp_le_exp.2
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Summable.sum_le_tsum P0 (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
          (Real.summable_nat_rpow.2 (by norm_num))

/-! ## 4. `f0 = z^Ω ψ` -/

theorem zOm_mul' (z : ℂ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    OmModel.zOm z (m * n) = OmModel.zOm z m * OmModel.zOm z n := by
  unfold OmModel.zOm
  rw [cardFactors_mul hm hn, pow_add]

theorem f0_mul (z : ℂ) {r : ℕ} (ψ : DirichletCharacter ℂ r) {d h : ℕ} (hh : h ≠ 0) (hd : d ∣ h) :
    (OmModel.zOm z d * ψ d) * (OmModel.zOm z (h / d) * ψ (h / d)) = OmModel.zOm z h * ψ h := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hh
  have he0 : e ≠ 0 := right_ne_zero_of_mul hh
  rw [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0), zOm_mul' z hd0 he0, Nat.cast_mul, map_mul]
  ring

theorem norm_f0_le (z : ℂ) (hz : ‖z‖ = 1) {r : ℕ} (ψ : DirichletCharacter ℂ r) (d : ℕ) :
    ‖OmModel.zOm z d * ψ d‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖OmModel.zOm z d‖ = 1 := by unfold OmModel.zOm; rw [norm_pow, hz, one_pow]
  rw [h1, one_mul]
  exact DirichletCharacter.norm_le_one ψ _

/-! ## 5. The statement -/

noncomputable def Gm (BB : Finset ℕ) (D r : ℕ) (w ε : ℝ) (x : ℕ × ℕ) : ℝ :=
  ((x.1.divisors.card : ℝ) * (x.1 : ℝ) ^ (ε - 1)) * (‖bet BB D r w x.2‖ * (x.2 : ℝ) ^ (ε - 1))

theorem Gm_nonneg (BB : Finset ℕ) (D r : ℕ) (w ε : ℝ) (x : ℕ × ℕ) : 0 ≤ Gm BB D r w ε x := by
  unfold Gm; positivity

theorem omConvSplit : OmPlan.OmConvSplit := by
  refine ⟨C1, ?_⟩
  intro BB D hD r ψ hr u1 hu1 w z hz
  have hD4 : D ∣ 4 := by rw [M0_eq] at hD; exact hD
  refine ⟨fun d => (OmModel.zOm z d * ψ d) * alp u1 (bb BB d) * bet BB D r w (co BB d), ?_, ?_⟩
  · -- the convolution identity
    intro h hh
    have hh0 : h ≠ 0 := by omega
    have hR : ∑ d ∈ h.divisors, (OmModel.zOm z d * ψ d) * alp u1 (bb BB d) * bet BB D r w (co BB d) *
        (OmModel.zOm z (h / d) * ψ (h / d)) =
        (OmModel.zOm z h * ψ h) * (u1 (bb BB h) * Gq BB D r w (co BB h)) := by
      calc ∑ d ∈ h.divisors, (OmModel.zOm z d * ψ d) * alp u1 (bb BB d) * bet BB D r w (co BB d) *
            (OmModel.zOm z (h / d) * ψ (h / d))
          = ∑ d ∈ h.divisors, (OmModel.zOm z h * ψ h) *
              (alp u1 (bb BB d) * bet BB D r w (co BB d)) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [← f0_mul z ψ hh0 (Nat.mem_divisors.1 hd).1]
            ring
        _ = (OmModel.zOm z h * ψ h) *
              ∑ d ∈ h.divisors, alp u1 (bb BB d) * bet BB D r w (co BB d) := by
            rw [Finset.mul_sum]
        _ = (OmModel.zOm z h * ψ h) * (u1 (bb BB h) * Gq BB D r w (co BB h)) := by
            congr 1
            have hs := sum_divisors_split BB hh0 (fun m t => alp u1 m * bet BB D r w t)
            beta_reduce at hs
            rw [hs, Finset.sum_product, ← sum_alp u1 (Nat.pos_of_ne_zero (bb_ne_zero BB h)),
              ← sum_bet BB D r w (co BB h), Finset.sum_mul_sum]
    beta_reduce
    rw [hR, Gq_apply BB D r w (co_ne_zero BB h), primeFactors_co]
    split_ifs with hc
    · have hprod : ∏ p ∈ h.primeFactors.filter (fun p : ℕ => p ∉ BB), Q BB D r w p =
          (((∏ p ∈ h.primeFactors.filter
              (fun p : ℕ => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)) : ℝ)) : ℂ) := by
        rw [Complex.ofReal_prod, Finset.prod_filter, Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro p hp
        by_cases h1 : p ∈ BB
        · rw [if_neg (not_not.2 h1), if_neg (fun h' => h'.1 h1)]
        · rw [if_pos h1]
          unfold Q
          rw [if_neg h1, if_neg (hc p hp h1)]
          by_cases h3 : (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r
          · rw [if_pos h3, if_pos ⟨h1, h3⟩]
          · rw [if_neg h3, if_neg (fun h' => h3 h'.2)]
      rw [hprod]
      unfold bb
      ring
    · push Not at hc
      obtain ⟨p, hp, h1, h2⟩ := hc
      have hQ0 : Q BB D r w p = 0 := by unfold Q; rw [if_neg h1, if_pos h2]
      rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hp, h1⟩) hQ0]
      ring
  · -- the moment bound
    intro ε Z hε0 hε1
    have hP0 : ∀ p ∈ (Finset.range (⌊w⌋₊ + 5)).filter Nat.Prime, p.Prime :=
      fun p hp => (Finset.mem_filter.1 hp).2
    have hA : ∀ d ∈ Icc 1 ⌊Z⌋₊,
        ‖(OmModel.zOm z d * ψ d) * alp u1 (bb BB d) * bet BB D r w (co BB d)‖ * (d : ℝ) ^ (ε - 1) ≤
          Gm BB D r w ε (bb BB d, co BB d) := by
      intro d hd
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.1 hd).1; omega
      have hsplit : (d : ℝ) ^ (ε - 1) = (bb BB d : ℝ) ^ (ε - 1) * (co BB d : ℝ) ^ (ε - 1) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, bb_mul_co BB hd0]
      rw [hsplit, norm_mul, norm_mul]
      unfold Gm
      have h1 := norm_f0_le z hz ψ d
      have h2 := norm_alp_le u1 hu1 (bb BB d)
      have h3 : 0 ≤ (bb BB d : ℝ) ^ (ε - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h4 : 0 ≤ (co BB d : ℝ) ^ (ε - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h5 := norm_nonneg (bet BB D r w (co BB d))
      have h6 := norm_nonneg (alp u1 (bb BB d))
      have h7 := norm_nonneg (OmModel.zOm z d * ψ d)
      calc ‖OmModel.zOm z d * ψ d‖ * ‖alp u1 (bb BB d)‖ * ‖bet BB D r w (co BB d)‖ *
            ((bb BB d : ℝ) ^ (ε - 1) * (co BB d : ℝ) ^ (ε - 1))
          ≤ 1 * ((bb BB d).divisors.card : ℝ) * ‖bet BB D r w (co BB d)‖ *
            ((bb BB d : ℝ) ^ (ε - 1) * (co BB d : ℝ) ^ (ε - 1)) := by gcongr
        _ = _ := by ring
    have hinj : Set.InjOn (fun d => (bb BB d, co BB d)) ((Icc 1 ⌊Z⌋₊ : Finset ℕ) : Set ℕ) := by
      intro d1 hd1 d2 hd2 heq
      have h1 : d1 ≠ 0 := by have := (Finset.mem_Icc.1 hd1).1; omega
      have h2 : d2 ≠ 0 := by have := (Finset.mem_Icc.1 hd2).1; omega
      simp only [Prod.mk.injEq] at heq
      rw [← bb_mul_co BB h1, ← bb_mul_co BB h2, heq.1, heq.2]
    have hsub : ((Icc 1 ⌊Z⌋₊).image (fun d => (bb BB d, co BB d))).filter
        (fun x => Gm BB D r w ε x ≠ 0) ⊆
        ((Icc 1 ⌊Z⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB)) ×ˢ
          (((Finset.range (⌊w⌋₊ + 5)).filter Nat.Prime).powerset.image
            (fun s : Finset ℕ => ∏ p ∈ s, p)) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_image] at hx
      obtain ⟨⟨d, hd, rfl⟩, hG⟩ := hx
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.1 hd).1; omega
      rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.pos_of_ne_zero (bb_ne_zero BB d),
          le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (bb_dvd_self BB hd0))
            (Finset.mem_Icc.1 hd).2⟩, fun p hp => mem_of_mem_pf_bb BB hp⟩
      · have hb : bet BB D r w (co BB d) ≠ 0 := by
          intro h0; apply hG; unfold Gm; rw [h0, norm_zero, zero_mul, mul_zero]
        obtain ⟨heq, hQ⟩ := bet_support BB D r w (co_ne_zero BB d) hb
        rw [Finset.mem_image]
        refine ⟨(co BB d).primeFactors, ?_, heq.symm⟩
        rw [Finset.mem_powerset]
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hpp⟩
        have hQp := hQ p hp
        unfold Q at hQp
        by_cases h1 : p ∈ BB
        · exact absurd (if_pos h1) hQp
        rw [if_neg h1] at hQp
        by_cases h2 : p ∣ D
        · have := Nat.le_of_dvd (by norm_num) (dvd_trans h2 hD4); omega
        rw [if_neg h2] at hQp
        by_cases h3 : (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r
        · have := Nat.le_floor h3.1; omega
        · exact absurd (if_neg h3) hQp
    calc _ ≤ ∑ d ∈ Icc 1 ⌊Z⌋₊, Gm BB D r w ε (bb BB d, co BB d) := Finset.sum_le_sum hA
      _ = ∑ x ∈ (Icc 1 ⌊Z⌋₊).image (fun d => (bb BB d, co BB d)), Gm BB D r w ε x :=
          (Finset.sum_image hinj).symm
      _ = ∑ x ∈ ((Icc 1 ⌊Z⌋₊).image (fun d => (bb BB d, co BB d))).filter
            (fun x => Gm BB D r w ε x ≠ 0), Gm BB D r w ε x := (Finset.sum_filter_ne_zero _).symm
      _ ≤ ∑ x ∈ ((Icc 1 ⌊Z⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB)) ×ˢ
            (((Finset.range (⌊w⌋₊ + 5)).filter Nat.Prime).powerset.image
              (fun s : Finset ℕ => ∏ p ∈ s, p)), Gm BB D r w ε x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Gm_nonneg BB D r w ε x)
      _ = (∑ m ∈ (Icc 1 ⌊Z⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB),
              (m.divisors.card : ℝ) * (m : ℝ) ^ (ε - 1)) *
            (∑ t ∈ ((Finset.range (⌊w⌋₊ + 5)).filter Nat.Prime).powerset.image
              (fun s : Finset ℕ => ∏ p ∈ s, p), ‖bet BB D r w t‖ * (t : ℝ) ^ (ε - 1)) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
          rfl
      _ ≤ (∑ m ∈ (Icc 1 ⌊Z⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB),
              (m.divisors.card : ℝ) * (m : ℝ) ^ (ε - 1)) * C1 := by
          apply mul_le_mul_of_nonneg_left (sum_S_le BB hD4 r w _ hP0 hε1)
          exact Finset.sum_nonneg (fun m _ => by positivity)
      _ = C1 * ∑ m ∈ (Icc 1 ⌊Z⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB),
              (m.divisors.card : ℝ) * (m : ℝ) ^ (ε - 1) := mul_comm _ _

end ConvSplit1603
