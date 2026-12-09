import OmFinalPlan
import TruncBrunCall1221
import OwnerOmegaBridge

/-!
# `OmFinalPlan.R5` and `OmFinalPlan.R6` (the two Pollack instances of lem:romega)

Proved from the two inner statements `Trunc.DCClass` (frozen in `TruncDefs`) and `TruncPlan.RecipAbs` (frozen in
`TruncPlan`), taken as hypotheses:

* `r5_of (hDC : Trunc.DCClass) (hRA : TruncPlan.RecipAbs) : OmFinalPlan.R5`
* `r6_of (hDC : Trunc.DCClass) (hRA : TruncPlan.RecipAbs) : OmFinalPlan.R6`

Pollack's theorem `Trunc.Pollack11` (the hypothesis of both plan statements) is used through the pack's transport
`TruncBrunCallPf1221.brunCall : TruncPlan.RecipAbs → TruncPlan.BrunCall` (file `TruncBrunCall1221`, pack `trunc`),
at `𝔞 = 1`, `ν = 0`: `BrunCall` is `Pollack11` at `β = 1/4`, `k = 1` on a window `(x, 2x]`. The constants are taken
in this order, before `X, r, w, P, d`: the class constants `A₁, A₂` of `DCClass` at `C = 2` (R5) or `C = 3` (R6),
then `C, x₀` of `BrunCall` at `(A₁, A₂, 1, 0)`, then `D` of `RecipAbs`, then the threshold of `(log X)^80 ≤ √X`.

(R5) For one `d`, `m = (n+2)/d` runs in `((X+1)/d, (2X+2)/d] = (x, 2x]`, `x = (X+1)/d`.
`F(m) = r^{Ω(m)}` on the squarefree `m` with no prime factor in `P`, `0` elsewhere (`F ≤ d₂`); the class at a prime
`q ≤ u = X/(log X)^80`, `q ∤ 2d`, is `2 d⁻¹ mod q` (`m` in it means `q ∣ n`, impossible for the prime `n > X ≥ u`).
Exponent: `∑_{p ≤ x} F(p)/p ≤ r (R(X+1) − V)` because every prime of `P` is `≤ X` (no prime tail is needed), and
`∑_{p ≤ x} |E_p|/p ≥ R(u) − ∑_{p ∣ 2d} 1/p` with the LOWER Mertens bound at `u ≥ √X`.

(R6) For one `d`, `m = N/d` runs in `(X/d, 3X/d] ⊆ (X/d, 2X/d] ∪ (2X/d, 4X/d]`: two windows, no classes.
`F(m) = h_w(m) r^{Ω(m)}` on the same set (`F ≤ d₃`), `F(p) ≤ r 1_{p ∉ P} + (9/2)/p`; `v_w = Π(w) h_w`
(`OwnerOmegaBridge.vw_eq`), `Π(w) ≤ 2`, `h_w(d m) = h_w(d) h_w(m)`, `h_w(d) ≤ 2^{ω(d)}`.

Nothing divides by `r`.
-/

namespace RomegaPollack1633

open Finset

/-! ## Divisor-function and factor-count tools -/

theorem omega_eq_card (n : ℕ) :
    ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
  rfl

theorem cardFactors_eq_card {n : ℕ} (hn : Squarefree n) :
    ArithmeticFunction.cardFactors n = n.primeFactors.card := by
  rw [← omega_eq_card]
  exact ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn).symm

theorem tau_succ (k n : ℕ) : TypeI.tau (k + 1) n = ∑ e ∈ n.divisors, TypeI.tau k e := by
  unfold TypeI.tau
  rw [pow_succ, ArithmeticFunction.mul_zeta_apply]

theorem tau_at_one (C : ℕ) : TypeI.tau C 1 = 1 := by
  unfold TypeI.tau
  exact (ArithmeticFunction.isMultiplicative_zeta.pow (k := C)).map_one

theorem tau_mult (C m n : ℕ) (h : Nat.Coprime m n) :
    TypeI.tau C (m * n) = TypeI.tau C m * TypeI.tau C n :=
  (ArithmeticFunction.isMultiplicative_zeta.pow (k := C)).map_mul_of_coprime h

theorem tau_prime (C p : ℕ) (hp : p.Prime) : TypeI.tau C p = C := by
  induction C with
  | zero => simp [TypeI.tau, hp.ne_one]
  | succ C ih =>
    rw [tau_succ, hp.divisors]
    simp [Ne.symm hp.ne_one, tau_at_one, ih, Nat.add_comm]

theorem tau_prime_prod (C : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    TypeI.tau C (∏ p ∈ s, p) = C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tau_at_one]
  | @insert p s hp ih =>
    have hpp : p.Prime := hs p (mem_insert_self p s)
    have hss : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hco : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact hpp.coprime_iff_not_dvd.mpr (by
        intro hdiv
        have heq : p = q := (Nat.dvd_prime (hss q hq)).mp hdiv |>.resolve_left hpp.ne_one
        exact hp (heq ▸ hq))
    rw [prod_insert hp, tau_mult C p _ hco, tau_prime C p hpp,
      ih hss, card_insert_of_notMem hp, pow_succ]
    exact Nat.mul_comm _ _

/-- `d_C(n) = C^{ω(n)}` for squarefree `n`. -/
theorem tau_sqfree (C : ℕ) {n : ℕ} (hn : Squarefree n) :
    (TypeI.tau C n : ℝ) = (C : ℝ) ^ n.primeFactors.card := by
  have h := tau_prime_prod C n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [Nat.prod_primeFactors_of_squarefree hn] at h
  rw [h, Nat.cast_pow]

/-! ## Freeness from `P` -/

theorem pfree_mul {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) (m n : ℕ) :
    (∀ q ∈ P, ¬ q ∣ m * n) ↔ (∀ q ∈ P, ¬ q ∣ m) ∧ (∀ q ∈ P, ¬ q ∣ n) := by
  constructor
  · intro h
    exact ⟨fun q hq hd => h q hq (dvd_mul_of_dvd_left hd n),
      fun q hq hd => h q hq (dvd_mul_of_dvd_right hd m)⟩
  · rintro ⟨h1, h2⟩ q hq hd
    rcases (hP q hq).dvd_mul.mp hd with h | h
    · exact h1 q hq h
    · exact h2 q hq h

theorem pfree_one {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) : ∀ q ∈ P, ¬ q ∣ 1 := by
  intro q hq hd
  exact (hP q hq).one_lt.ne' (Nat.dvd_one.mp hd)

theorem pfree_prime {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hp : p.Prime) :
    (∀ q ∈ P, ¬ q ∣ p) ↔ p ∉ P := by
  constructor
  · intro h hpP
    exact h p hpP dvd_rfl
  · intro h q hq hd
    have : q = p := (Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp hd
    exact h (this ▸ hq)

theorem cond_mul {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {m n : ℕ} (hmn : Nat.Coprime m n) :
    (Squarefree (m * n) ∧ ∀ q ∈ P, ¬ q ∣ m * n) ↔
      (Squarefree m ∧ ∀ q ∈ P, ¬ q ∣ m) ∧ (Squarefree n ∧ ∀ q ∈ P, ¬ q ∣ n) := by
  rw [Nat.squarefree_mul_iff, pfree_mul hP]
  constructor
  · rintro ⟨⟨-, h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    exact ⟨⟨hmn, h1, h2⟩, h3, h4⟩

/-! ## The weights `h_w`, `Π(w)` -/

theorem hw_one (w : ℝ) : OmegaSD.hw w 1 = 1 := by
  simp [OmegaSD.hw]

theorem hw_mul (w : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : Nat.Coprime m n) :
    OmegaSD.hw w (m * n) = OmegaSD.hw w m * OmegaSD.hw w n := by
  unfold OmegaSD.hw
  rw [Nat.primeFactors_mul hm hn, filter_union]
  exact prod_union (disjoint_filter_filter hc.disjoint_primeFactors)

theorem hw_nonneg (w : ℝ) (n : ℕ) : 0 ≤ OmegaSD.hw w n := by
  unfold OmegaSD.hw
  apply prod_nonneg
  intro p hp
  have h2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
  apply div_nonneg <;> linarith

theorem hw_le_pow (w : ℝ) (n : ℕ) : OmegaSD.hw w n ≤ 2 ^ n.primeFactors.card := by
  unfold OmegaSD.hw
  calc ∏ p ∈ n.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ w), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ ∏ p ∈ n.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ w), (2 : ℝ) := by
        apply prod_le_prod₀
        · intro p hp
          have h2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
          apply div_nonneg <;> linarith
        · intro p hp
          have h3' : 3 ≤ p := (mem_filter.mp hp).2.1
          have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h3'
          rw [div_le_iff₀ (by linarith)]
          linarith
    _ = 2 ^ (n.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ w)).card := prod_const 2
    _ ≤ 2 ^ n.primeFactors.card := pow_le_pow_right₀ (by norm_num) (card_filter_le _ _)

/-- At a prime, `h_w(p) ≤ 1 + 3/p`. -/
theorem hw_prime_le (w : ℝ) {p : ℕ} (hp : p.Prime) : OmegaSD.hw w p ≤ 1 + 3 / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold OmegaSD.hw
  rw [hp.primeFactors, filter_singleton]
  split_ifs with h
  · rw [prod_singleton]
    have h3' : 3 ≤ p := h.1
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h3'
    rw [div_le_iff₀ (by linarith)]
    have e1 : (1 + 3 / (p : ℝ)) * ((p : ℝ) - 2) = (p : ℝ) + 1 - 6 / (p : ℝ) := by
      field_simp
      ring
    have e2 : 6 / (p : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hp0]
      linarith
    rw [e1]
    linarith
  · rw [prod_empty]
    have : 0 ≤ 3 / (p : ℝ) := by positivity
    linarith

theorem piW_le_two (w : ℝ) : OmegaSD.PiW w ≤ 2 := by
  unfold OmegaSD.PiW
  have h : ∏ p ∈ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ 2 < p), (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have h3' : 3 ≤ p := (mem_filter.mp hp).2.2
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h3'
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by nlinarith)]
        nlinarith
      linarith
    · intro p _
      have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
  linarith

/-! ## The two functions of Pollack's class -/

/-- (R5): `r^{Ω(m)}` on the squarefree `m` with no prime factor in `P`, `0` elsewhere. -/
noncomputable def F5 (r : ℝ) (P : Finset ℕ) (m : ℕ) : ℝ := by
  classical
  exact if Squarefree m ∧ ∀ q ∈ P, ¬ q ∣ m then r ^ ArithmeticFunction.cardFactors m else 0

/-- (R6): `h_w(m) r^{Ω(m)}` on the squarefree `m` with no prime factor in `P`, `0` elsewhere. -/
noncomputable def F6 (r w : ℝ) (P : Finset ℕ) (m : ℕ) : ℝ := by
  classical
  exact if Squarefree m ∧ ∀ q ∈ P, ¬ q ∣ m then
    OmegaSD.hw w m * r ^ ArithmeticFunction.cardFactors m else 0

theorem F5_one (r : ℝ) {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) : F5 r P 1 = 1 := by
  unfold F5
  rw [ite_eq_left ⟨squarefree_one, pfree_one hP⟩, ArithmeticFunction.cardFactors_one, pow_zero]

theorem F6_one (r w : ℝ) {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) : F6 r w P 1 = 1 := by
  unfold F6
  rw [ite_eq_left ⟨squarefree_one, pfree_one hP⟩, ArithmeticFunction.cardFactors_one, pow_zero, hw_one,
    mul_one]

theorem F5_mul (r : ℝ) {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) (m n : ℕ) (hmn : Nat.Coprime m n) :
    F5 r P (m * n) = F5 r P m * F5 r P n := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    rw [(Nat.coprime_zero_left n).mp hmn]
    simp [F5_one r hP]
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    rw [(Nat.coprime_zero_right m).mp hmn]
    simp [F5_one r hP]
  unfold F5
  by_cases hA : Squarefree m ∧ ∀ q ∈ P, ¬ q ∣ m
  · by_cases hB : Squarefree n ∧ ∀ q ∈ P, ¬ q ∣ n
    · rw [ite_eq_left ((cond_mul hP hmn).mpr ⟨hA, hB⟩), ite_eq_left hA, ite_eq_left hB,
        ArithmeticFunction.cardFactors_mul hm0.ne' hn0.ne', pow_add]
    · rw [ite_eq_right (fun h => hB ((cond_mul hP hmn).mp h).2), ite_eq_right hB, mul_zero]
  · rw [ite_eq_right (fun h => hA ((cond_mul hP hmn).mp h).1), ite_eq_right hA, zero_mul]

theorem F6_mul (r w : ℝ) {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) (m n : ℕ) (hmn : Nat.Coprime m n) :
    F6 r w P (m * n) = F6 r w P m * F6 r w P n := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    rw [(Nat.coprime_zero_left n).mp hmn]
    simp [F6_one r w hP]
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    rw [(Nat.coprime_zero_right m).mp hmn]
    simp [F6_one r w hP]
  unfold F6
  by_cases hA : Squarefree m ∧ ∀ q ∈ P, ¬ q ∣ m
  · by_cases hB : Squarefree n ∧ ∀ q ∈ P, ¬ q ∣ n
    · rw [ite_eq_left ((cond_mul hP hmn).mpr ⟨hA, hB⟩), ite_eq_left hA, ite_eq_left hB,
        ArithmeticFunction.cardFactors_mul hm0.ne' hn0.ne', pow_add, hw_mul w hm0.ne' hn0.ne' hmn]
      ring
    · rw [ite_eq_right (fun h => hB ((cond_mul hP hmn).mp h).2), ite_eq_right hB, mul_zero]
  · rw [ite_eq_right (fun h => hA ((cond_mul hP hmn).mp h).1), ite_eq_right hA, zero_mul]

theorem F5_nonneg {r : ℝ} (hr : 0 < r) (P : Finset ℕ) (m : ℕ) : 0 ≤ F5 r P m := by
  unfold F5
  split_ifs
  · positivity
  · exact le_refl 0

theorem F6_nonneg {r : ℝ} (hr : 0 < r) (w : ℝ) (P : Finset ℕ) (m : ℕ) : 0 ≤ F6 r w P m := by
  unfold F6
  split_ifs
  · exact mul_nonneg (hw_nonneg w m) (by positivity)
  · exact le_refl 0

theorem F5_mult {r : ℝ} (hr : 0 < r) {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) :
    Trunc.MultNN (F5 r P) :=
  ⟨F5_one r hP, F5_mul r hP, F5_nonneg hr P⟩

theorem F6_mult {r : ℝ} (hr : 0 < r) (w : ℝ) {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) :
    Trunc.MultNN (F6 r w P) :=
  ⟨F6_one r w hP, F6_mul r w hP, F6_nonneg hr w P⟩

theorem F5_le_tau {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) (P : Finset ℕ) (n : ℕ) :
    F5 r P n ≤ (TypeI.tau 2 n : ℝ) := by
  unfold F5
  split_ifs with h
  · rw [tau_sqfree 2 h.1, cardFactors_eq_card h.1]
    push_cast
    exact pow_le_pow_left₀ hr.le hr2 _
  · exact Nat.cast_nonneg _

theorem F6_le_tau {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 3 / 2) (w : ℝ) (P : Finset ℕ) (n : ℕ) :
    F6 r w P n ≤ (TypeI.tau 3 n : ℝ) := by
  unfold F6
  split_ifs with h
  · rw [tau_sqfree 3 h.1, cardFactors_eq_card h.1]
    calc OmegaSD.hw w n * r ^ n.primeFactors.card
        ≤ 2 ^ n.primeFactors.card * (3 / 2 : ℝ) ^ n.primeFactors.card :=
          mul_le_mul (hw_le_pow w n) (pow_le_pow_left₀ hr.le hr2 _) (by positivity) (by positivity)
      _ = ((3 : ℕ) : ℝ) ^ n.primeFactors.card := by rw [← mul_pow]; norm_num
  · exact Nat.cast_nonneg _

theorem F5_prime {r : ℝ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hp : p.Prime) :
    F5 r P p = if p ∈ P then 0 else r := by
  unfold F5
  by_cases hpP : p ∈ P
  · rw [ite_eq_right (fun h => (pfree_prime hP hp).mp h.2 hpP), ite_eq_left hpP]
  · rw [ite_eq_left ⟨Irreducible.squarefree hp, (pfree_prime hP hp).mpr hpP⟩, ite_eq_right hpP,
      ArithmeticFunction.cardFactors_apply_prime hp, pow_one]

theorem F6_prime_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 3 / 2) (w : ℝ) {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hp : p.Prime) :
    F6 r w P p ≤ (if p ∈ P then 0 else r) + 9 / 2 / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h92 : 0 ≤ 9 / 2 / (p : ℝ) := by positivity
  unfold F6
  by_cases hpP : p ∈ P
  · rw [ite_eq_right (fun h => (pfree_prime hP hp).mp h.2 hpP), ite_eq_left hpP]
    linarith
  · rw [ite_eq_left ⟨Irreducible.squarefree hp, (pfree_prime hP hp).mpr hpP⟩, ite_eq_right hpP,
      ArithmeticFunction.cardFactors_apply_prime hp, pow_one]
    have h1 : OmegaSD.hw w p * r ≤ (1 + 3 / (p : ℝ)) * r :=
      mul_le_mul_of_nonneg_right (hw_prime_le w hp) hr0.le
    have h2 : 3 / (p : ℝ) * r ≤ 9 / 2 / p := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp0]
      linarith
    have h3 : (1 + 3 / (p : ℝ)) * r = r + 3 / (p : ℝ) * r := by ring
    linarith

/-! ## The residue classes of (R5): `d c ≡ 2 (mod q)` -/

/-- The class `c` with `d c ≡ 2 (mod q)`. -/
noncomputable def cls (d q : ℕ) : ℕ := ((2 : ZMod q) * ((d : ZMod q))⁻¹).val

/-- One class `2 d⁻¹ mod q` at the primes `q ≤ u` with `q ∤ 2d`; no class elsewhere. -/
noncomputable def E5 (u : ℝ) (d : ℕ) (q : ℕ) : Finset ℕ := by
  classical
  exact if q.Prime ∧ (q : ℝ) ≤ u ∧ ¬ q ∣ 2 * d then {cls d q} else ∅

theorem coprime_of_not_dvd_two_mul {d p : ℕ} (hp : p.Prime) (h : ¬ p ∣ 2 * d) : Nat.Coprime d p :=
  Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => h (dvd_mul_of_dvd_right hd 2)))

theorem e5_guard (u : ℝ) (d : ℕ) :
    ∀ p : ℕ, p.Prime → E5 u d p ⊆ Finset.Ioo 0 p ∧ (E5 u d p).card ≤ 1 := by
  classical
  intro p hp
  unfold E5
  split_ifs with h
  · refine ⟨?_, by simp⟩
    rw [singleton_subset_iff, mem_Ioo]
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨-, -, hp2d⟩ := h
    refine ⟨Nat.pos_of_ne_zero ?_, ZMod.val_lt _⟩
    intro h0
    rw [cls, ZMod.val_eq_zero] at h0
    have hinv := ZMod.coe_mul_inv_eq_one d (coprime_of_not_dvd_two_mul hp hp2d)
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 2 * ((d : ZMod p) * (d : ZMod p)⁻¹) := by rw [hinv, mul_one]
        _ = (2 * (d : ZMod p)⁻¹) * d := by ring
        _ = 0 := by rw [h0, zero_mul]
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    have hdv := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2'
    exact hp2d (dvd_mul_of_dvd_left hdv d)
  · simp

theorem e5_empty {u x : ℝ} (hux : u ≤ x) {d p : ℕ} (hp : x < (p : ℝ)) : E5 u d p = ∅ := by
  classical
  unfold E5
  rw [ite_eq_right]
  rintro ⟨-, hpu, -⟩
  linarith

/-- If `d m = n + 2` with `n` prime and `n > u`, then `m` avoids every class of `E5 u d`. -/
theorem e5_avoid {u : ℝ} {d n m p : ℕ} (hdm : d * m = n + 2) (hn : n.Prime) (hun : u < (n : ℝ))
    (hp : p.Prime) : m % p ∉ E5 u d p := by
  classical
  unfold E5
  split_ifs with h
  · rw [mem_singleton]
    intro heq
    obtain ⟨-, hpu, hp2d⟩ := h
    have : NeZero p := ⟨hp.ne_zero⟩
    have hinv := ZMod.coe_mul_inv_eq_one d (coprime_of_not_dvd_two_mul hp hp2d)
    have hm : (m : ZMod p) = 2 * ((d : ZMod p))⁻¹ := by
      rw [← ZMod.natCast_mod m p, heq, cls, ZMod.natCast_zmod_val]
    have h2 : ((n + 2 : ℕ) : ZMod p) = 2 := by
      rw [← hdm]
      push_cast
      rw [hm]
      calc (d : ZMod p) * (2 * (d : ZMod p)⁻¹) = 2 * ((d : ZMod p) * (d : ZMod p)⁻¹) := by ring
        _ = 2 := by rw [hinv, mul_one]
    have hn0 : ((n : ℕ) : ZMod p) = 0 := by
      push_cast at h2
      linear_combination h2
    have hpn : p ∣ n := (CharP.cast_eq_zero_iff (ZMod p) p n).mp hn0
    have hpeq : p = n := (Nat.prime_dvd_prime_iff_eq hp hn).mp hpn
    subst hpeq
    linarith
  · simp

/-! ## Growth, Mertens, and the exponent -/

/-- `(log X)^80 ≤ √X` for large `X`. -/
theorem growth : ∃ X1 : ℝ, ∀ X : ℝ, X1 ≤ X → Real.log X ^ (80 : ℕ) ≤ √X := by
  have h := (isLittleO_log_rpow_rpow_atTop (80 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp h
  refine ⟨max X1 1, fun X hX => ?_⟩
  have hX1' := hX1 X ((le_max_left _ _).trans hX)
  have hX1le : 1 ≤ X := (le_max_right _ _).trans hX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hX1'
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
  exact_mod_cast hX1'

/-- Upper Mertens on `[2, 3X]`: `R(t) ≤ log log X + 1 + D`. -/
theorem mertens_up {D : ℝ}
    (hD : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D)
    {X t : ℝ} (hX : 3 ≤ X) (ht2 : 2 ≤ t) (ht : t ≤ 3 * X) :
    ∑ p ∈ (Icc 1 ⌊t⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log X) + 1 + D := by
  have h1 := (abs_le.mp (hD t ht2)).2
  have hXpos : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have h2 : Real.log t ≤ 2 * Real.log X := by
    calc Real.log t ≤ Real.log (3 * X) := Real.log_le_log (by linarith) ht
      _ = Real.log 3 + Real.log X := Real.log_mul (by norm_num) hXpos.ne'
      _ ≤ 2 * Real.log X := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) hX]
  have h3 : Real.log (Real.log t) ≤ Real.log (Real.log X) + 1 := by
    calc Real.log (Real.log t) ≤ Real.log (2 * Real.log X) := Real.log_le_log hlt h2
      _ = Real.log 2 + Real.log (Real.log X) := Real.log_mul (by norm_num) hlX.ne'
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  linarith

/-- Lower Mertens above `√X`: `R(t) ≥ log log X − 1 − D`. -/
theorem mertens_low {D : ℝ}
    (hD : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D)
    {X t : ℝ} (hX : 3 ≤ X) (ht2 : 2 ≤ t) (ht : √X ≤ t) :
    Real.log (Real.log X) - 1 - D ≤ ∑ p ∈ (Icc 1 ⌊t⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have h1 := (abs_le.mp (hD t ht2)).1
  have hXpos : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have h2 : Real.log X / 2 ≤ Real.log t := by
    rw [← Real.log_sqrt hXpos.le]
    exact Real.log_le_log (Real.sqrt_pos.mpr hXpos) ht
  have h3 : Real.log (Real.log X) - 1 ≤ Real.log (Real.log t) := by
    calc Real.log (Real.log X) - 1 ≤ Real.log (Real.log X) - Real.log 2 := by
          linarith [Real.log_two_lt_d9]
      _ = Real.log (Real.log X / 2) := (Real.log_div hlX.ne' (by norm_num)).symm
      _ ≤ Real.log (Real.log t) := Real.log_le_log (by positivity) h2
  linarith

/-- The positive part of the exponent: if `f(p) ≤ r 1_{p ∉ P} + K/p` at the primes, `x ≤ Y`, and every prime of `P`
is `≤ X ≤ Y`, then `∑_{p ≤ x} f(p)/p ≤ r (R(Y) − ∑_{q ∈ P} 1/q) + K`. No tail of `P` above `x` is needed. -/
theorem partA {P : Finset ℕ} {X x Y r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hxY : x ≤ Y) (hXY : X ≤ Y)
    (hP : ∀ q ∈ P, q.Prime ∧ 2 < q ∧ (q : ℝ) ≤ X) (f : ℕ → ℝ)
    (hf : ∀ p : ℕ, p.Prime → f p ≤ (if p ∈ P then 0 else r) + K / (p : ℝ)) :
    ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p / (p : ℝ) ≤
      r * (∑ p ∈ (Icc 1 ⌊Y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - ∑ q ∈ P, (1 : ℝ) / (q : ℝ)) + K := by
  classical
  have hPY : P ⊆ (Icc 1 ⌊Y⌋₊).filter Nat.Prime := by
    intro q hq
    obtain ⟨hqp, -, hqX⟩ := hP q hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.one_le, Nat.le_floor (hqX.trans hXY)⟩, hqp⟩
  have hsub : (Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ (Icc 1 ⌊Y⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp1, hpp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp1).1,
      (mem_Icc.mp hp1).2.trans (Nat.floor_mono hxY)⟩, hpp⟩
  have hsq : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
    calc ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹
        ≤ ∑ i ∈ Ioo 1 (⌊x⌋₊ + 1), ((i : ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨hp1, hpp⟩ := mem_filter.mp hp
            exact mem_Ioo.mpr ⟨hpp.one_lt, Nat.lt_succ_of_le (mem_Icc.mp hp1).2⟩
          · intro i _ _
            positivity
      _ ≤ 2 / (((1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le 1 _
      _ = 1 := by norm_num
  calc ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p / (p : ℝ)
      ≤ ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
          ((if p ∈ P then 0 else r / (p : ℝ)) + K * ((p : ℝ) ^ 2)⁻¹) := by
        apply sum_le_sum
        intro p hp
        have hpp := (mem_filter.mp hp).2
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have hpne : (p : ℝ) ≠ 0 := hp0.ne'
        calc f p / (p : ℝ) ≤ ((if p ∈ P then 0 else r) + K / (p : ℝ)) / (p : ℝ) :=
              div_le_div_of_nonneg_right (hf p hpp) hp0.le
          _ = (if p ∈ P then 0 else r / (p : ℝ)) + K * ((p : ℝ) ^ 2)⁻¹ := by
              split_ifs
              · field_simp
                ring
              · field_simp
    _ = ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (if p ∈ P then 0 else r / (p : ℝ)) +
          K * ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ ∑ p ∈ (Icc 1 ⌊Y⌋₊).filter Nat.Prime, (if p ∈ P then 0 else r / (p : ℝ)) + K * 1 := by
        apply add_le_add
        · apply sum_le_sum_of_subset_of_nonneg hsub
          intro p _ _
          split_ifs
          · exact le_refl 0
          · exact div_nonneg hr (Nat.cast_nonneg p)
        · exact mul_le_mul_of_nonneg_left hsq hK
    _ = r * (∑ p ∈ (Icc 1 ⌊Y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - ∑ q ∈ P, (1 : ℝ) / (q : ℝ)) + K := by
        rw [mul_one]
        congr 1
        have h1 : ∑ p ∈ (Icc 1 ⌊Y⌋₊).filter Nat.Prime, (if p ∈ P then 0 else r / (p : ℝ)) =
            ∑ p ∈ (Icc 1 ⌊Y⌋₊).filter Nat.Prime, r / (p : ℝ) -
              ∑ p ∈ (Icc 1 ⌊Y⌋₊).filter Nat.Prime, (if p ∈ P then r / (p : ℝ) else 0) := by
          rw [← sum_sub_distrib]
          apply sum_congr rfl
          intro p _
          split_ifs <;> ring
        rw [h1, sum_ite_mem, inter_eq_right.mpr hPY, mul_sub, mul_sum, mul_sum]
        congr 1 <;> apply sum_congr rfl <;> intro p _ <;> ring

/-- The classes of (R5) remove `R(u) − ∑_{p ∣ 2d} 1/p` from the exponent (`u ≤ x`). -/
theorem partB {u x : ℝ} (hu0 : 0 ≤ u) (hux : u ≤ x) {d : ℕ} (hd : d ≠ 0) :
    ∑ p ∈ (Icc 1 ⌊u⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        ∑ p ∈ (2 * d).primeFactors, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((E5 u d p).card : ℝ) / (p : ℝ) := by
  classical
  have hsub : (Icc 1 ⌊u⌋₊).filter Nat.Prime ⊆ (Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp1, hpp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp1).1,
      (mem_Icc.mp hp1).2.trans (Nat.floor_mono hux)⟩, hpp⟩
  have h2d : 2 * d ≠ 0 := by omega
  have key : ∑ p ∈ (Icc 1 ⌊u⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Icc 1 ⌊u⌋₊).filter Nat.Prime, ((E5 u d p).card : ℝ) / (p : ℝ) +
        ∑ p ∈ (Icc 1 ⌊u⌋₊).filter Nat.Prime, (if p ∣ 2 * d then (1 : ℝ) / (p : ℝ) else 0) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp1, hpp⟩ := mem_filter.mp hp
    have hpu : (p : ℝ) ≤ u := (Nat.le_floor_iff hu0).mp (mem_Icc.mp hp1).2
    by_cases hdv : p ∣ 2 * d
    · rw [ite_eq_left hdv]
      have : (0 : ℝ) ≤ ((E5 u d p).card : ℝ) / (p : ℝ) := by positivity
      linarith
    · rw [ite_eq_right hdv, add_zero]
      have hE : E5 u d p = {cls d p} := by
        unfold E5
        rw [ite_eq_left ⟨hpp, hpu, hdv⟩]
      rw [hE, card_singleton, Nat.cast_one]
  have hbad : ∑ p ∈ (Icc 1 ⌊u⌋₊).filter Nat.Prime, (if p ∣ 2 * d then (1 : ℝ) / (p : ℝ) else 0) ≤
      ∑ p ∈ (2 * d).primeFactors, (1 : ℝ) / (p : ℝ) := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp1, hdv⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp1).2, hdv, h2d⟩
    · intro p _ _
      positivity
  have hext : ∑ p ∈ (Icc 1 ⌊u⌋₊).filter Nat.Prime, ((E5 u d p).card : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((E5 u d p).card : ℝ) / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  linarith

/-- `exp(∑_{p ∣ 2d} 1/p) ≤ 2 · 2^{ω(d)}`. -/
theorem exp_pf_le {d : ℕ} (hd : d ≠ 0) :
    Real.exp (∑ p ∈ (2 * d).primeFactors, (1 : ℝ) / (p : ℝ)) ≤
      2 * 2 ^ ArithmeticFunction.cardDistinctFactors d := by
  have hcard : (2 * d).primeFactors.card ≤ 1 + d.primeFactors.card := by
    rw [Nat.primeFactors_mul two_ne_zero hd, Nat.prime_two.primeFactors]
    calc ({2} ∪ d.primeFactors).card ≤ ({2} : Finset ℕ).card + d.primeFactors.card := card_union_le _ _
      _ = 1 + d.primeFactors.card := by rw [card_singleton]
  have hsum : ∑ p ∈ (2 * d).primeFactors, (1 : ℝ) / (p : ℝ) ≤
      ((1 + d.primeFactors.card : ℕ) : ℝ) * (1 / 2) := by
    calc ∑ p ∈ (2 * d).primeFactors, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ (2 * d).primeFactors, (1 / 2 : ℝ) := by
          apply sum_le_sum
          intro p hp
          have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
      _ = ((2 * d).primeFactors.card : ℝ) * (1 / 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((1 + d.primeFactors.card : ℕ) : ℝ) * (1 / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact_mod_cast hcard
  have he : Real.exp (1 / 2) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.log_two_gt_d9]
  calc Real.exp (∑ p ∈ (2 * d).primeFactors, (1 : ℝ) / (p : ℝ))
      ≤ Real.exp (((1 + d.primeFactors.card : ℕ) : ℝ) * (1 / 2)) := Real.exp_le_exp.mpr hsum
    _ = Real.exp (1 / 2) ^ (1 + d.primeFactors.card) := Real.exp_nat_mul _ _
    _ ≤ 2 ^ (1 + d.primeFactors.card) := pow_le_pow_left₀ (Real.exp_pos _).le he _
    _ = 2 * 2 ^ ArithmeticFunction.cardDistinctFactors d := by rw [omega_eq_card, pow_add, pow_one]

/-- `x / log x ≤ 4X/(d log X)` on `√X ≤ x ≤ 2X/d`. -/
theorem xlog_le {X x d : ℝ} (hX : 1 < X) (hd : 0 < d) (hx : √X ≤ x) (hx2 : x ≤ 2 * X / d) :
    x / Real.log x ≤ 4 * X / (d * Real.log X) := by
  have hXpos : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos hX
  have hsx : 0 < √X := Real.sqrt_pos.mpr hXpos
  have hlx : Real.log X / 2 ≤ Real.log x := by
    rw [← Real.log_sqrt hXpos.le]
    exact Real.log_le_log hsx hx
  calc x / Real.log x ≤ (2 * X / d) / (Real.log X / 2) :=
        div_le_div₀ (by positivity) hx2 (by positivity) hlx
    _ = 4 * X / (d * Real.log X) := by
        field_simp
        ring

/-- `X/t ≥ √X` when `0 < t ≤ (log X)^80 ≤ √X`. -/
theorem sqrt_le_div {X t : ℝ} (hX : 0 < X) (ht : 0 < t) (htD : t ≤ Real.log X ^ (80 : ℕ))
    (hgrow : Real.log X ^ (80 : ℕ) ≤ √X) : √X ≤ X / t := by
  rw [le_div_iff₀ ht]
  calc √X * t ≤ √X * √X := mul_le_mul_of_nonneg_left (htD.trans hgrow) (Real.sqrt_nonneg X)
    _ = X := Real.mul_self_sqrt hX.le

/-! ## (R5): one `d`, the first sum -/

/-- The core of (R5), for any finite set `S` of `n` of the range with `n` prime, `Split d (n+2)` and `n+2` free of
`P`. `hB` is `TruncPlan.BrunCall` at `𝔞 = 1`, `ν = 0` after its constants `CB, xB` are chosen. -/
theorem r5_core {A1 : ℝ} {A2 : ℝ → ℝ} {CB xB D : ℝ}
    (hcls : ∀ F : ℕ → ℝ, Trunc.MultNN F → (∀ n : ℕ, 1 ≤ n → F n ≤ (TypeI.tau 2 n : ℝ)) →
      Trunc.PClass A1 A2 F)
    (hB : ∀ x : ℝ, xB ≤ x → ∀ (F : ℕ → ℝ) (E : ℕ → Finset ℕ) (S : Finset ℕ), Trunc.PClass A1 A2 F →
        (∀ p : ℕ, p.Prime → E p ⊆ Finset.Ioo 0 p ∧ (E p).card ≤ 1) →
        (∀ p : ℕ, p.Prime → x < (p : ℝ) → E p = ∅) →
        S ⊆ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ →
        (∀ n ∈ S, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → (((1 : ℕ) : ℤ) * (n : ℤ) + 0).toNat % p ∉ E p) →
        ∑ n ∈ S, Trunc.atR F (((1 : ℕ) : ℤ) * (n : ℤ) + 0) ≤
          CB * (x / Real.log x) *
            Real.exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (F p - ((E p).card : ℝ)) / (p : ℝ)))
    (hD : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D)
    {X : ℝ} (hX16 : 16 ≤ X) (hgrow : Real.log X ^ (80 : ℕ) ≤ √X) (hxB : max xB 2 ≤ √X)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 3 / 2)
    {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ 2 < q ∧ (q : ℝ) ≤ X)
    {d : ℕ} (hd1 : 1 ≤ d) (hdD : (d : ℝ) ≤ Real.log X ^ (80 : ℕ))
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ n.Prime ∧ OmFinalPlan.Split d (n + 2) ∧
      ∀ q ∈ P, ¬ q ∣ n + 2) :
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
      16 * max CB 0 * Real.exp (5 / 2 * (1 + D)) * OmFinalPlan.W d * (X / d) *
        Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) := by
  classical
  have hXpos : 0 < X := by linarith
  have hX3 : 3 ≤ X := by linarith
  have hlX1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    linarith [Real.exp_one_lt_d9]
  have hlXpos : 0 < Real.log X := by linarith
  have hlne : Real.log X ≠ 0 := hlXpos.ne'
  have hD80 : 1 ≤ Real.log X ^ (80 : ℕ) := one_le_pow₀ hlX1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd0 : d ≠ 0 := by omega
  have hPp : ∀ q ∈ P, q.Prime := fun q hq => (hP q hq).1
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 2 le_rfl)
  have h2sq : 2 ≤ √X := (le_max_right _ _).trans hxB
  -- the scales `u = X/(log X)^80 ≤ x = (X+1)/d`
  have hu_sq : √X ≤ X / Real.log X ^ (80 : ℕ) := sqrt_le_div hXpos (by linarith) le_rfl hgrow
  have hu_X : X / Real.log X ^ (80 : ℕ) ≤ X := div_le_self hXpos.le hD80
  have hux : X / Real.log X ^ (80 : ℕ) ≤ (X + 1) / d :=
    div_le_div₀ (by linarith) (by linarith) hdpos hdD
  have hx_sq : √X ≤ (X + 1) / d := hu_sq.trans hux
  have hx_B : xB ≤ (X + 1) / d := (le_max_left _ _).trans (hxB.trans hx_sq)
  have hu2 : 2 ≤ X / Real.log X ^ (80 : ℕ) := h2sq.trans hu_sq
  have hx_le : (X + 1) / d ≤ X + 1 := div_le_self (by linarith) hd1'
  have hx_2 : (X + 1) / d ≤ 2 * X / d := div_le_div_of_nonneg_right (by linarith) hdpos.le
  have hx0 : 0 ≤ (X + 1) / d := by positivity
  -- the map `n ↦ m = (n+2)/d`
  have hmm : ∀ n ∈ S, d * ((n + 2) / d) = n + 2 ∧ Squarefree ((n + 2) / d) ∧
      (∀ q ∈ P, ¬ q ∣ (n + 2) / d) ∧ (X + 1) / d < (((n + 2) / d : ℕ) : ℝ) ∧
      (((n + 2) / d : ℕ) : ℝ) ≤ 2 * ((X + 1) / d) ∧ 0 < (n + 2) / d := by
    intro n hn
    obtain ⟨hnI, -, hsp, hnP⟩ := hS n hn
    obtain ⟨hdv, hsq, -⟩ := hsp
    have hreal := TruncBrunCallPf1221.interval_real hXpos.le hnI
    have hdm : d * ((n + 2) / d) = n + 2 := Nat.mul_div_cancel' hdv
    have hcast : (((n + 2) / d : ℕ) : ℝ) = ((n : ℝ) + 2) / d := by
      rw [eq_div_iff hdne, mul_comm]
      exact_mod_cast hdm
    refine ⟨hdm, hsq, ?_, ?_, ?_, ?_⟩
    · intro q hq hqd
      exact hnP q hq (hqd.trans (Dvd.intro_left d hdm))
    · rw [hcast]
      exact div_lt_div_of_pos_right (by linarith) hdpos
    · rw [hcast, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hdpos.le
    · rcases Nat.eq_zero_or_pos ((n + 2) / d) with h0 | h0
      · rw [h0, mul_zero] at hdm
        omega
      · exact h0
  -- each term: `Λ(n) r^{Ω(n+2)} ≤ 2 log X (3/2)^{Ω(d)} F(m)`
  have hterm : ∀ n ∈ S,
      ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
        (2 * Real.log X * (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors d) * F5 r P ((n + 2) / d) := by
    intro n hn
    obtain ⟨hnI, hnp, -, -⟩ := hS n hn
    obtain ⟨hdm, hsq, hpf, -, -, hpos⟩ := hmm n hn
    have hreal := TruncBrunCallPf1221.interval_real hXpos.le hnI
    have hF : F5 r P ((n + 2) / d) = r ^ ArithmeticFunction.cardFactors ((n + 2) / d) := by
      unfold F5
      rw [ite_eq_left ⟨hsq, hpf⟩]
    have hΩ : ArithmeticFunction.cardFactors (n + 2) =
        ArithmeticFunction.cardFactors d + ArithmeticFunction.cardFactors ((n + 2) / d) := by
      conv_lhs => rw [← hdm]
      exact ArithmeticFunction.cardFactors_mul hd0 hpos.ne'
    have hlogn : Real.log n ≤ 2 * Real.log X := by
      calc Real.log n ≤ Real.log (2 * X) := Real.log_le_log (by exact_mod_cast hnp.pos) hreal.2
        _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hXpos.ne'
        _ ≤ 2 * Real.log X := by
            linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ X)]
    have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hnp.one_lt.le)
    have hrd : r ^ ArithmeticFunction.cardFactors d ≤ (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors d :=
      pow_le_pow_left₀ hr0.le hr1 _
    have hrm : 0 ≤ r ^ ArithmeticFunction.cardFactors ((n + 2) / d) := by positivity
    rw [ArithmeticFunction.vonMangoldt_apply_prime hnp, hΩ, pow_add, hF]
    calc Real.log n * (r ^ ArithmeticFunction.cardFactors d *
            r ^ ArithmeticFunction.cardFactors ((n + 2) / d))
        ≤ (2 * Real.log X) * ((3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors d *
            r ^ ArithmeticFunction.cardFactors ((n + 2) / d)) :=
          mul_le_mul hlogn (mul_le_mul_of_nonneg_right hrd hrm) (by positivity) (by linarith)
      _ = _ := by ring
  -- regroup by `m`
  have hinj : Set.InjOn (fun n : ℕ => (n + 2) / d) (S : Set ℕ) := by
    intro a ha b hb hab
    have hab' : (a + 2) / d = (b + 2) / d := hab
    have h1 := (hmm a ha).1
    have h2 := (hmm b hb).1
    have : a + 2 = b + 2 := by rw [← h1, ← h2, hab']
    omega
  have hsum1 : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
      (2 * Real.log X * (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors d) *
        ∑ m ∈ S.image (fun n : ℕ => (n + 2) / d), F5 r P m := by
    rw [sum_image hinj, mul_sum]
    exact sum_le_sum hterm
  -- Pollack through `BrunCall` at `x = (X+1)/d`
  have hFcls : Trunc.PClass A1 A2 (F5 r P) :=
    hcls _ (F5_mult hr0 hPp) (fun n _ => F5_le_tau hr0 (by linarith) P n)
  have hsub : S.image (fun n : ℕ => (n + 2) / d) ⊆ Ioc ⌊(X + 1) / d⌋₊ ⌊2 * ((X + 1) / d)⌋₊ := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨-, -, -, h1, h2, -⟩ := hmm n hn
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hx0).mpr h1, (Nat.le_floor_iff (by linarith)).mpr h2⟩
  have havoid : ∀ m ∈ S.image (fun n : ℕ => (n + 2) / d), ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (X + 1) / d →
      (((1 : ℕ) : ℤ) * (m : ℤ) + 0).toNat % p ∉ E5 (X / Real.log X ^ (80 : ℕ)) d p := by
    intro m hm p hp _
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hnI, hnp, -, -⟩ := hS n hn
    have hreal := TruncBrunCallPf1221.interval_real hXpos.le hnI
    have hz : (((1 : ℕ) : ℤ) * ((((n + 2) / d : ℕ)) : ℤ) + 0).toNat = (n + 2) / d := by
      rw [Nat.cast_one, one_mul, add_zero, Int.toNat_natCast]
    rw [hz]
    exact e5_avoid (hmm n hn).1 hnp (by linarith) hp
  have hBr := hB ((X + 1) / d) hx_B (F5 r P) (E5 (X / Real.log X ^ (80 : ℕ)) d)
    (S.image (fun n : ℕ => (n + 2) / d)) hFcls (e5_guard _ d) (fun p _ hp => e5_empty hux hp) hsub havoid
  have hatR : ∑ m ∈ S.image (fun n : ℕ => (n + 2) / d), Trunc.atR (F5 r P) (((1 : ℕ) : ℤ) * (m : ℤ) + 0) =
      ∑ m ∈ S.image (fun n : ℕ => (n + 2) / d), F5 r P m := by
    apply sum_congr rfl
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    have hpos := (hmm n hn).2.2.2.2.2
    unfold Trunc.atR
    rw [Nat.cast_one, one_mul, add_zero, ite_eq_left (by exact_mod_cast hpos), Int.toNat_natCast]
  -- the exponent
  have hexp : ∑ p ∈ (Icc 1 ⌊(X + 1) / d⌋₊).filter Nat.Prime,
        (F5 r P p - ((E5 (X / Real.log X ^ (80 : ℕ)) d p).card : ℝ)) / (p : ℝ) ≤
      (r - 1) * Real.log (Real.log X) - r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ) + 5 / 2 * (1 + D) +
        ∑ p ∈ (2 * d).primeFactors, (1 : ℝ) / (p : ℝ) := by
    have hsplit : ∑ p ∈ (Icc 1 ⌊(X + 1) / d⌋₊).filter Nat.Prime,
          (F5 r P p - ((E5 (X / Real.log X ^ (80 : ℕ)) d p).card : ℝ)) / (p : ℝ) =
        ∑ p ∈ (Icc 1 ⌊(X + 1) / d⌋₊).filter Nat.Prime, F5 r P p / (p : ℝ) -
          ∑ p ∈ (Icc 1 ⌊(X + 1) / d⌋₊).filter Nat.Prime,
            ((E5 (X / Real.log X ^ (80 : ℕ)) d p).card : ℝ) / (p : ℝ) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      ring
    have hA := partA hr0.le le_rfl hx_le (by linarith : X ≤ X + 1) hP (F5 r P)
      (fun p hp => by rw [F5_prime hPp hp, zero_div, add_zero])
    have hBl := partB (by linarith : (0 : ℝ) ≤ X / Real.log X ^ (80 : ℕ)) hux hd0
    have hMu := mertens_up hD hX3 (by linarith : (2 : ℝ) ≤ X + 1) (by linarith : X + 1 ≤ 3 * X)
    have hMl := mertens_low hD hX3 hu2 hu_sq
    have h1 := mul_le_mul_of_nonneg_left hMu hr0.le
    have h2 : r * (1 + D) ≤ 3 / 2 * (1 + D) := mul_le_mul_of_nonneg_right hr1 (by linarith)
    rw [hsplit]
    linarith
  have hexp2 : Real.exp (∑ p ∈ (Icc 1 ⌊(X + 1) / d⌋₊).filter Nat.Prime,
        (F5 r P p - ((E5 (X / Real.log X ^ (80 : ℕ)) d p).card : ℝ)) / (p : ℝ)) ≤
      Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) *
        Real.exp (5 / 2 * (1 + D)) * (2 * 2 ^ ArithmeticFunction.cardDistinctFactors d) := by
    calc _ ≤ Real.exp ((r - 1) * Real.log (Real.log X) - r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ) +
            5 / 2 * (1 + D) + ∑ p ∈ (2 * d).primeFactors, (1 : ℝ) / (p : ℝ)) :=
          Real.exp_le_exp.mpr hexp
      _ = Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) *
            Real.exp (5 / 2 * (1 + D)) * Real.exp (∑ p ∈ (2 * d).primeFactors, (1 : ℝ) / (p : ℝ)) := by
          rw [Real.rpow_def_of_pos hlXpos, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_pf_le hd0)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hlXpos.le _) (Real.exp_pos _).le) (Real.exp_pos _).le)
  -- assembly
  have hxl := xlog_le (by linarith : (1 : ℝ) < X) hdpos hx_sq hx_2
  have hxl0 : 0 ≤ (X + 1) / d / Real.log ((X + 1) / d) :=
    div_nonneg hx0 (Real.log_nonneg (by linarith))
  have hM : ∑ m ∈ S.image (fun n : ℕ => (n + 2) / d), F5 r P m ≤
      max CB 0 * (4 * X / (d * Real.log X)) *
        (Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) *
          Real.exp (5 / 2 * (1 + D)) * (2 * 2 ^ ArithmeticFunction.cardDistinctFactors d)) := by
    rw [← hatR]
    calc _ ≤ _ := hBr
      _ ≤ max CB 0 * ((X + 1) / d / Real.log ((X + 1) / d)) *
            Real.exp (∑ p ∈ (Icc 1 ⌊(X + 1) / d⌋₊).filter Nat.Prime,
              (F5 r P p - ((E5 (X / Real.log X ^ (80 : ℕ)) d p).card : ℝ)) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxl0)
            (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hxl (le_max_right _ _)) hexp2 (Real.exp_pos _).le
            (mul_nonneg (le_max_right _ _) (div_nonneg (by linarith) (mul_nonneg hdpos.le hlXpos.le)))
  calc _ ≤ (2 * Real.log X * (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors d) *
          ∑ m ∈ S.image (fun n : ℕ => (n + 2) / d), F5 r P m := hsum1
    _ ≤ (2 * Real.log X * (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors d) *
          (max CB 0 * (4 * X / (d * Real.log X)) *
            (Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) *
              Real.exp (5 / 2 * (1 + D)) * (2 * 2 ^ ArithmeticFunction.cardDistinctFactors d))) :=
        mul_le_mul_of_nonneg_left hM (mul_nonneg (mul_nonneg (by norm_num) hlXpos.le) (by positivity))
    _ = _ := by
        unfold OmFinalPlan.W
        field_simp
        ring

/-- `OmFinalPlan.R5` from `Trunc.DCClass` and `TruncPlan.RecipAbs`. -/
theorem r5_of (hDC : Trunc.DCClass) (hRA : TruncPlan.RecipAbs) : OmFinalPlan.R5 := by
  intro hPoll
  obtain ⟨A1, A2, hA1, hA2, hcls⟩ := hDC 2 (by norm_num)
  obtain ⟨CB, xB, hB⟩ := TruncBrunCallPf1221.brunCall hRA hPoll A1 A2 1 0 hA1 hA2 le_rfl
  obtain ⟨D, hD⟩ := hRA
  obtain ⟨X1, hX1⟩ := growth
  refine ⟨16 * max CB 0 * Real.exp (5 / 2 * (1 + D)), max (max X1 16) ((max xB 2) ^ 2), ?_⟩
  intro X hX r hr0 hr1 P hP d hd1 hdD
  have hXX1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX16 : 16 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXB : (max xB 2) ^ 2 ≤ X := (le_max_right _ _).trans hX
  have hm2 : (0 : ℝ) ≤ max xB 2 := by have := le_max_right xB 2; linarith
  have hsq : max xB 2 ≤ √X := (Real.le_sqrt hm2 (by linarith)).mpr hXB
  exact r5_core hcls hB hD hX16 (hX1 X hXX1) hsq hr0 hr1 hP hd1 hdD _
    (fun n hn => mem_filter.mp hn)

/-! ## (R6): one `d`, the second sum -/

/-- The core of (R6), for any finite set `S` of `N` of the range with `Split d N` and `N` free of `P`
(the parity of `N` is not used). Two windows `(X/d, 2X/d]`, `(2X/d, 4X/d]`, no classes. -/
theorem r6_core {A1 : ℝ} {A2 : ℝ → ℝ} {CB xB D : ℝ}
    (hcls : ∀ F : ℕ → ℝ, Trunc.MultNN F → (∀ n : ℕ, 1 ≤ n → F n ≤ (TypeI.tau 3 n : ℝ)) →
      Trunc.PClass A1 A2 F)
    (hB : ∀ x : ℝ, xB ≤ x → ∀ (F : ℕ → ℝ) (E : ℕ → Finset ℕ) (S : Finset ℕ), Trunc.PClass A1 A2 F →
        (∀ p : ℕ, p.Prime → E p ⊆ Finset.Ioo 0 p ∧ (E p).card ≤ 1) →
        (∀ p : ℕ, p.Prime → x < (p : ℝ) → E p = ∅) →
        S ⊆ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ →
        (∀ n ∈ S, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → (((1 : ℕ) : ℤ) * (n : ℤ) + 0).toNat % p ∉ E p) →
        ∑ n ∈ S, Trunc.atR F (((1 : ℕ) : ℤ) * (n : ℤ) + 0) ≤
          CB * (x / Real.log x) *
            Real.exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (F p - ((E p).card : ℝ)) / (p : ℝ)))
    (hD : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D)
    {X : ℝ} (hX16 : 16 ≤ X) (hgrow : Real.log X ^ (80 : ℕ) ≤ √X) (hxB : max xB 2 ≤ √X)
    {r w : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 3 / 2) (hw3 : 3 ≤ w)
    {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ 2 < q ∧ (q : ℝ) ≤ X)
    {d : ℕ} (hd1 : 1 ≤ d) (hdD : (d : ℝ) ≤ Real.log X ^ (80 : ℕ))
    (S : Finset ℕ)
    (hS : ∀ N ∈ S, N ∈ Ioc ⌊X⌋₊ ⌊3 * X⌋₊ ∧ OmFinalPlan.Split d N ∧ ∀ q ∈ P, ¬ q ∣ N) :
    ∑ N ∈ S, SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N ≤
      16 * max CB 0 * Real.exp (3 / 2 * (1 + D) + 9 / 2) * OmFinalPlan.W d * (X / d) *
        Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) := by
  classical
  have hXpos : 0 < X := by linarith
  have hX3 : 3 ≤ X := by linarith
  have hlX1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    linarith [Real.exp_one_lt_d9]
  have hlXpos : 0 < Real.log X := by linarith
  have hlne : Real.log X ≠ 0 := hlXpos.ne'
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd0 : d ≠ 0 := by omega
  have hPp : ∀ q ∈ P, q.Prime := fun q hq => (hP q hq).1
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 2 le_rfl)
  have h2sq : 2 ≤ √X := (le_max_right _ _).trans hxB
  have hy_sq : √X ≤ X / d := sqrt_le_div hXpos hdpos hdD hgrow
  have hy0 : 0 ≤ X / d := by positivity
  -- the map `N ↦ m = N/d`
  have hmm : ∀ N ∈ S, d * (N / d) = N ∧ Squarefree (N / d) ∧ Nat.Coprime d (N / d) ∧
      (∀ q ∈ P, ¬ q ∣ N / d) ∧ X / d < ((N / d : ℕ) : ℝ) ∧ ((N / d : ℕ) : ℝ) ≤ 3 * X / d ∧
      0 < N / d ∧ 1 ≤ N := by
    intro N hN
    obtain ⟨hNI, hsp, hNP⟩ := hS N hN
    obtain ⟨hdv, hsq, hcop⟩ := hsp
    have hN1r : X < (N : ℝ) := (Nat.floor_lt hXpos.le).mp (mem_Ioc.mp hNI).1
    have hN2r : (N : ℝ) ≤ 3 * X := (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hNI).2
    have hdm : d * (N / d) = N := Nat.mul_div_cancel' hdv
    have hcast : ((N / d : ℕ) : ℝ) = (N : ℝ) / d := by
      rw [eq_div_iff hdne, mul_comm]
      exact_mod_cast hdm
    have hN1 : 1 ≤ N := by
      have h0 : (0 : ℝ) < N := by linarith
      have h0' : 0 < N := by exact_mod_cast h0
      omega
    refine ⟨hdm, hsq, hcop, ?_, ?_, ?_, ?_, hN1⟩
    · intro q hq hqd
      exact hNP q hq (hqd.trans (Dvd.intro_left d hdm))
    · rw [hcast]
      exact div_lt_div_of_pos_right hN1r hdpos
    · rw [hcast]
      exact div_le_div_of_nonneg_right hN2r hdpos.le
    · rcases Nat.eq_zero_or_pos (N / d) with h0 | h0
      · rw [h0, mul_zero] at hdm
        omega
      · exact h0
  -- each term: `v_w(N) r^{Ω(N)} ≤ 2 W(d) F(m)`
  have hterm : ∀ N ∈ S, SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N ≤
      (2 * OmFinalPlan.W d) * F6 r w P (N / d) := by
    intro N hN
    obtain ⟨hdm, hsq, hcop, hpf, -, -, hpos, hN1⟩ := hmm N hN
    have hF : F6 r w P (N / d) = OmegaSD.hw w (N / d) * r ^ ArithmeticFunction.cardFactors (N / d) := by
      unfold F6
      rw [ite_eq_left ⟨hsq, hpf⟩]
    have hvw : SqModel.vw 2 w N = OmegaSD.PiW w * (OmegaSD.hw w d * OmegaSD.hw w (N / d)) := by
      rw [OwnerOmegaBridge.vw_eq w (by linarith) N hN1]
      congr 1
      conv_lhs => rw [← hdm]
      exact hw_mul w hd0 hpos.ne' hcop
    have hΩ : ArithmeticFunction.cardFactors N =
        ArithmeticFunction.cardFactors d + ArithmeticFunction.cardFactors (N / d) := by
      conv_lhs => rw [← hdm]
      exact ArithmeticFunction.cardFactors_mul hd0 hpos.ne'
    have hdW : OmegaSD.hw w d * r ^ ArithmeticFunction.cardFactors d ≤ OmFinalPlan.W d := by
      unfold OmFinalPlan.W
      rw [mul_comm ((3 / 2 : ℝ) ^ _), omega_eq_card]
      exact mul_le_mul (hw_le_pow w d) (pow_le_pow_left₀ hr0.le hr1 _) (by positivity) (by positivity)
    have hF0 : 0 ≤ F6 r w P (N / d) := F6_nonneg hr0 w P (N / d)
    rw [hvw, hΩ, pow_add]
    calc OmegaSD.PiW w * (OmegaSD.hw w d * OmegaSD.hw w (N / d)) *
          (r ^ ArithmeticFunction.cardFactors d * r ^ ArithmeticFunction.cardFactors (N / d))
        = OmegaSD.PiW w * (OmegaSD.hw w d * r ^ ArithmeticFunction.cardFactors d) *
            F6 r w P (N / d) := by
          rw [hF]
          ring
      _ ≤ 2 * OmFinalPlan.W d * F6 r w P (N / d) := by
          apply mul_le_mul_of_nonneg_right _ hF0
          exact mul_le_mul (piW_le_two w) hdW
            (mul_nonneg (hw_nonneg w d) (by positivity)) (by norm_num)
  -- regroup by `m`
  have hinj : Set.InjOn (fun N : ℕ => N / d) (S : Set ℕ) := by
    intro a ha b hb hab
    have hab' : a / d = b / d := hab
    have h1 := (hmm a ha).1
    have h2 := (hmm b hb).1
    rw [← h1, ← h2, hab']
  have hsum1 : ∑ N ∈ S, SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N ≤
      (2 * OmFinalPlan.W d) * ∑ m ∈ S.image (fun N : ℕ => N / d), F6 r w P m := by
    rw [sum_image hinj, mul_sum]
    exact sum_le_sum hterm
  have hFcls : Trunc.PClass A1 A2 (F6 r w P) :=
    hcls _ (F6_mult hr0 w hPp) (fun n _ => F6_le_tau hr0 hr1 w P n)
  -- one window `(x, 2x]` with `√X ≤ x ≤ 2X/d`
  have hwin : ∀ (x : ℝ) (U : Finset ℕ), √X ≤ x → x ≤ 2 * X / d → U ⊆ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ →
      ∑ m ∈ U, F6 r w P m ≤ max CB 0 * (4 * X / (d * Real.log X)) *
        (Real.log X ^ r * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) *
          Real.exp (3 / 2 * (1 + D) + 9 / 2)) := by
    intro x U hx1 hx2 hU
    have hxB' : xB ≤ x := (le_max_left _ _).trans (hxB.trans hx1)
    have hx0 : 0 ≤ x := (Real.sqrt_nonneg X).trans hx1
    have h1x : 1 ≤ x := by linarith
    have hx2X : x ≤ 2 * X := hx2.trans (div_le_self (by linarith) hd1')
    have hBr := hB x hxB' (F6 r w P) (fun _ => ∅) U hFcls (fun p _ => by simp) (fun _ _ _ => rfl) hU
      (fun _ _ _ _ _ => by simp)
    simp only [card_empty, Nat.cast_zero, sub_zero] at hBr
    have hatR : ∑ m ∈ U, Trunc.atR (F6 r w P) (((1 : ℕ) : ℤ) * (m : ℤ) + 0) = ∑ m ∈ U, F6 r w P m := by
      apply sum_congr rfl
      intro m hm
      have hm0 : 0 < m := by
        have := (mem_Ioc.mp (hU hm)).1
        omega
      unfold Trunc.atR
      rw [Nat.cast_one, one_mul, add_zero, ite_eq_left (by exact_mod_cast hm0), Int.toNat_natCast]
    have hexp : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F6 r w P p / (p : ℝ) ≤
        r * Real.log (Real.log X) - r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ) + (3 / 2 * (1 + D) + 9 / 2) := by
      have hA := partA hr0.le (by norm_num : (0 : ℝ) ≤ 9 / 2) hx2X (by linarith : X ≤ 2 * X) hP
        (F6 r w P) (fun p hp => F6_prime_le hr0 hr1 w hPp hp)
      have hMu := mertens_up hD hX3 (by linarith : (2 : ℝ) ≤ 2 * X) (by linarith : 2 * X ≤ 3 * X)
      have h1 := mul_le_mul_of_nonneg_left hMu hr0.le
      have h2 : r * (1 + D) ≤ 3 / 2 * (1 + D) := mul_le_mul_of_nonneg_right hr1 (by linarith)
      linarith
    have hxl := xlog_le (by linarith : (1 : ℝ) < X) hdpos hx1 hx2
    have hxl0 : 0 ≤ x / Real.log x := div_nonneg hx0 (Real.log_nonneg h1x)
    calc ∑ m ∈ U, F6 r w P m = ∑ m ∈ U, Trunc.atR (F6 r w P) (((1 : ℕ) : ℤ) * (m : ℤ) + 0) := hatR.symm
      _ ≤ CB * (x / Real.log x) * Real.exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F6 r w P p / (p : ℝ)) :=
          hBr
      _ ≤ max CB 0 * (x / Real.log x) *
            Real.exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F6 r w P p / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxl0)
            (Real.exp_pos _).le
      _ ≤ max CB 0 * (4 * X / (d * Real.log X)) *
            (Real.log X ^ r * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) *
              Real.exp (3 / 2 * (1 + D) + 9 / 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hxl (le_max_right _ _)) _ (Real.exp_pos _).le
            (mul_nonneg (le_max_right _ _) (div_nonneg (by linarith) (mul_nonneg hdpos.le hlXpos.le)))
          calc Real.exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F6 r w P p / (p : ℝ))
              ≤ Real.exp (r * Real.log (Real.log X) - r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ) +
                  (3 / 2 * (1 + D) + 9 / 2)) := Real.exp_le_exp.mpr hexp
            _ = _ := by
                rw [Real.rpow_def_of_pos hlXpos, ← Real.exp_add, ← Real.exp_add]
                congr 1
                ring
  -- the two windows
  have hT1 : (S.image (fun N : ℕ => N / d)).filter (fun m : ℕ => (m : ℝ) ≤ 2 * (X / d)) ⊆
      Ioc ⌊X / d⌋₊ ⌊2 * (X / d)⌋₊ := by
    intro m hm
    obtain ⟨hmT, hm2⟩ := mem_filter.mp hm
    obtain ⟨N, hN, rfl⟩ := mem_image.mp hmT
    obtain ⟨-, -, -, -, h1, -, -, -⟩ := hmm N hN
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hy0).mpr h1, (Nat.le_floor_iff (by linarith)).mpr hm2⟩
  have hT2 : (S.image (fun N : ℕ => N / d)).filter (fun m : ℕ => ¬ (m : ℝ) ≤ 2 * (X / d)) ⊆
      Ioc ⌊2 * (X / d)⌋₊ ⌊2 * (2 * (X / d))⌋₊ := by
    intro m hm
    obtain ⟨hmT, hm2⟩ := mem_filter.mp hm
    obtain ⟨N, hN, rfl⟩ := mem_image.mp hmT
    obtain ⟨-, -, -, -, -, h2, -, -⟩ := hmm N hN
    have h4 : (2 : ℝ) * (2 * (X / d)) = 4 * X / d := by ring
    have h2' : ((N / d : ℕ) : ℝ) ≤ 2 * (2 * (X / d)) := by
      rw [h4]
      exact h2.trans (div_le_div_of_nonneg_right (by linarith) hdpos.le)
    exact mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr (not_le.mp hm2),
      (Nat.le_floor_iff (by linarith)).mpr h2'⟩
  have hW1 := hwin (X / d) _ hy_sq (div_le_div_of_nonneg_right (by linarith) hdpos.le) hT1
  have hW2 := hwin (2 * (X / d)) _ (by linarith) (mul_div_assoc (2 : ℝ) X d).symm.le hT2
  have hsplitT := sum_filter_add_sum_filter_not (S.image (fun N : ℕ => N / d))
    (fun m : ℕ => (m : ℝ) ≤ 2 * (X / d)) (F6 r w P)
  calc _ ≤ (2 * OmFinalPlan.W d) * ∑ m ∈ S.image (fun N : ℕ => N / d), F6 r w P m := hsum1
    _ ≤ (2 * OmFinalPlan.W d) * (2 * (max CB 0 * (4 * X / (d * Real.log X)) *
          (Real.log X ^ r * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) *
            Real.exp (3 / 2 * (1 + D) + 9 / 2)))) := by
        apply mul_le_mul_of_nonneg_left _ (by unfold OmFinalPlan.W; positivity)
        rw [← hsplitT]
        linarith
    _ = _ := by
        rw [Real.rpow_sub_one hlne]
        field_simp
        ring

/-- `OmFinalPlan.R6` from `Trunc.DCClass` and `TruncPlan.RecipAbs`. -/
theorem r6_of (hDC : Trunc.DCClass) (hRA : TruncPlan.RecipAbs) : OmFinalPlan.R6 := by
  intro hPoll
  obtain ⟨A1, A2, hA1, hA2, hcls⟩ := hDC 3 (by norm_num)
  obtain ⟨CB, xB, hB⟩ := TruncBrunCallPf1221.brunCall hRA hPoll A1 A2 1 0 hA1 hA2 le_rfl
  obtain ⟨D, hD⟩ := hRA
  obtain ⟨X1, hX1⟩ := growth
  refine ⟨16 * max CB 0 * Real.exp (3 / 2 * (1 + D) + 9 / 2), max (max X1 16) ((max xB 2) ^ 2), ?_⟩
  intro X hX r w hr0 hr1 hw3 P hP d hd1 hdD
  have hXX1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX16 : 16 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXB : (max xB 2) ^ 2 ≤ X := (le_max_right _ _).trans hX
  have hm2 : (0 : ℝ) ≤ max xB 2 := by have := le_max_right xB 2; linarith
  have hsq : max xB 2 ≤ √X := (Real.le_sqrt hm2 (by linarith)).mpr hXB
  exact r6_core hcls hB hD hX16 (hX1 X hXX1) hsq hr0 hr1 hw3 hP hd1 hdD _
    (fun N hN => by
      obtain ⟨h1, -, h2, h3⟩ := mem_filter.mp hN
      exact ⟨h1, h2, h3⟩)

end RomegaPollack1633
