import DkPlan

/-!
# Proof of `DkPlan.Sieve` (node n10 of DkModel, issue unit)

The identity (S0)+(S4). Write `D = (Pw w h).divisors`, `μ = moebius`.
* Split at `E` (`split_at`): the bracket is `∑_{e ∈ D} μ e A e − ∑_{e ∈ D} μ e B e / φ e`.
* (S0) (`stepB`): the left side is `cZ ∑_{e ∈ D} μ e A e`: reindex `N = n + h`, then
 `1[all primes of n exceed w] = 1[(N,|h|) = 1] 1[no q ∈ PP divides n]` (`Bkey`, uses `h ≠ 0`, `|h| < w`), and
 `1[no q ∈ PP divides n] = ∑_{e ∈ D} μ e 1[e ∣ n]` (`sum_fB`).
* (S4) (`stepC`): `∑_{N ∈ I} d_k(N) v(N) = cZ ∑_{e ∈ D} μ e B e / φ e`, from
 `∑_{e ∈ D} μ e 1[(N,e) = 1]/φ e = ∏_{q ∈ PP, q ∤ N} (1 − 1/(q−1))` (`prod_fC`).
Both Möbius sums are `IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree` for `P = ∏_{q ∈ PP} q`.
-/

namespace Sieve1344

open Finset

/-- A product of a finset of primes is squarefree. -/
theorem squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq)
  · intro p hp
    exact (hS p hp).squarefree

/-- The weighted Möbius sum over the divisors of a product of distinct primes. -/
theorem sum_moebius_prod_primes {R : Type*} [CommRing R] (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (f : ArithmeticFunction R) (hf : f.IsMultiplicative) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, ((ArithmeticFunction.moebius d : ℤ) : R) * f d =
      ∏ p ∈ S, (1 - f p) := by
  rw [← ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree f hf
    (squarefree_prod_primes S hS), Nat.primeFactors_prod hS]

theorem mem_PP {w : ℝ} {h : ℤ} {q : ℕ} :
    q ∈ DkPlan.PP w h ↔ (1 ≤ q ∧ q ≤ ⌊w⌋₊) ∧ q.Prime ∧ ¬ ((q : ℤ) ∣ h) := by
  unfold DkPlan.PP
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem PP_prime (w : ℝ) (h : ℤ) : ∀ p ∈ DkPlan.PP w h, p.Prime :=
  fun _ hp => (mem_PP.1 hp).2.1

/-! ## (S4) -/

/-- `e ↦ 1[(N, e) = 1]/φ(e)`. -/
noncomputable def fC (N : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun e => (if Nat.Coprime N e then (1 : ℂ) else 0) / (Nat.totient e : ℂ), by simp⟩

theorem fC_apply (N e : ℕ) :
    fC N e = (if Nat.Coprime N e then (1 : ℂ) else 0) / (Nat.totient e : ℂ) := rfl

theorem fC_mult (N : ℕ) : (fC N).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · rw [fC_apply]
    simp
  · intro m n hmn
    rw [fC_apply, fC_apply, fC_apply, Nat.totient_mul hmn, Nat.cast_mul]
    by_cases c1 : Nat.Coprime N m
    · by_cases c2 : Nat.Coprime N n
      · rw [if_pos (Nat.Coprime.mul_right c1 c2), if_pos c1, if_pos c2, div_mul_div_comm, one_mul]
      · rw [if_neg (fun H => c2 (Nat.coprime_mul_iff_right.1 H).2), if_neg c2]
        simp
    · rw [if_neg (fun H => c1 (Nat.coprime_mul_iff_right.1 H).1), if_neg c1]
      simp

theorem prod_fC (w : ℝ) (h : ℤ) (N : ℕ) :
    ∏ q ∈ DkPlan.PP w h, (1 - fC N q) =
      ∏ q ∈ (DkPlan.PP w h).filter (fun q : ℕ => ¬ q ∣ N), (1 - 1 / ((q : ℂ) - 1)) := by
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro q hq
  have hqp := PP_prime w h q hq
  have hcop : N.Coprime q ↔ ¬ q ∣ N := by
    rw [Nat.coprime_comm]
    exact hqp.coprime_iff_not_dvd
  rw [fC_apply, Nat.totient_prime hqp, Nat.cast_sub hqp.one_le, Nat.cast_one]
  by_cases hd : q ∣ N
  · rw [if_neg (fun H => (hcop.1 H) hd), if_neg (not_not.2 hd), zero_div, sub_zero]
  · rw [if_pos (hcop.2 hd), if_pos hd]

theorem vw_eq (h : ℤ) (w : ℝ) (N : ℕ) :
    ((DkPlan.vw h w N : ℝ) : ℂ) = ((DkModel.cZ w : ℝ) : ℂ) *
      ∑ e ∈ (DkPlan.Pw w h).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ((if Nat.Coprime N (h.natAbs * e) then (1 : ℂ) else 0) / (Nat.totient e : ℂ)) := by
  have hsplit : ∀ e ∈ (DkPlan.Pw w h).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ((if Nat.Coprime N (h.natAbs * e) then (1 : ℂ) else 0) / (Nat.totient e : ℂ)) =
      (if Nat.Coprime N h.natAbs then (1 : ℂ) else 0) *
        (((ArithmeticFunction.moebius e : ℤ) : ℂ) * fC N e) := by
    intro e _
    rw [fC_apply]
    by_cases c1 : Nat.Coprime N h.natAbs
    · by_cases c2 : Nat.Coprime N e
      · rw [if_pos (Nat.Coprime.mul_right c1 c2), if_pos c1, if_pos c2]
        ring
      · rw [if_neg (fun H => c2 (Nat.coprime_mul_iff_right.1 H).2), if_pos c1, if_neg c2]
        ring
    · rw [if_neg (fun H => c1 (Nat.coprime_mul_iff_right.1 H).1), if_neg c1]
      ring
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
  unfold DkPlan.Pw
  rw [sum_moebius_prod_primes _ (PP_prime w h) _ (fC_mult N), prod_fC]
  unfold DkPlan.vw
  by_cases c1 : Nat.Coprime N h.natAbs
  · rw [if_pos c1, if_pos c1]
    push_cast
    ring
  · rw [if_neg c1, if_neg c1]
    push_cast
    ring

/-- (S4): the main term. -/
theorem stepC (k : ℕ) (h : ℤ) (x w : ℝ) :
    ∑ N ∈ DkPlan.Ival x h, Titch.dk k N * ((DkPlan.vw h w N : ℝ) : ℂ) =
      ((DkModel.cZ w : ℝ) : ℂ) * ∑ e ∈ (DkPlan.Pw w h).divisors,
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.Be k h x e / (Nat.totient e : ℂ) := by
  have hB : ∀ e ∈ (DkPlan.Pw w h).divisors,
      ((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.Be k h x e / (Nat.totient e : ℂ) =
        ∑ N ∈ DkPlan.Ival x h, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          (if Nat.Coprime N (h.natAbs * e) then Titch.dk k N else 0) / (Nat.totient e : ℂ) := by
    intro e _
    unfold DkPlan.Be
    rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_congr rfl hB, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro N _
  rw [vw_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases c : Nat.Coprime N (h.natAbs * e)
  · rw [if_pos c, if_pos c]
    ring
  · rw [if_neg c, if_neg c]
    ring

/-! ## (S0) -/

/-- `e ↦ 1[e ∣ m]` (with value `0` at `0`). -/
noncomputable def fB (m : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun e => if e ∣ m ∧ e ≠ 0 then (1 : ℂ) else 0, by simp⟩

theorem fB_apply (m e : ℕ) : fB m e = if e ∣ m ∧ e ≠ 0 then (1 : ℂ) else 0 := rfl

theorem fB_mult (m : ℕ) : (fB m).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · rw [fB_apply]
    simp
  · intro a b hab
    rw [fB_apply, fB_apply, fB_apply]
    have key : (a * b ∣ m ∧ a * b ≠ 0) ↔ ((a ∣ m ∧ a ≠ 0) ∧ (b ∣ m ∧ b ≠ 0)) := by
      constructor
      · rintro ⟨hd, hne⟩
        exact ⟨⟨dvd_trans (dvd_mul_right a b) hd, left_ne_zero_of_mul hne⟩,
          ⟨dvd_trans (dvd_mul_left b a) hd, right_ne_zero_of_mul hne⟩⟩
      · rintro ⟨⟨ha, ha0⟩, ⟨hb, hb0⟩⟩
        exact ⟨hab.mul_dvd_of_dvd_of_dvd ha hb, mul_ne_zero ha0 hb0⟩
    by_cases h1 : a ∣ m ∧ a ≠ 0
    · by_cases h2 : b ∣ m ∧ b ≠ 0
      · rw [if_pos (key.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
      · rw [if_neg (fun H => h2 (key.1 H).2), if_neg h2, mul_zero]
    · rw [if_neg (fun H => h1 (key.1 H).1), if_neg h1, zero_mul]

theorem sum_fB (w : ℝ) (h : ℤ) (n : ℕ) :
    ∑ e ∈ (DkPlan.Pw w h).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) * fB n e =
      if ∀ q ∈ DkPlan.PP w h, ¬ q ∣ n then (1 : ℂ) else 0 := by
  unfold DkPlan.Pw
  rw [sum_moebius_prod_primes _ (PP_prime w h) _ (fB_mult n), ← Finset.prod_boole]
  apply Finset.prod_congr rfl
  intro q hq
  have hq0 : q ≠ 0 := (PP_prime w h q hq).ne_zero
  rw [fB_apply]
  by_cases hd : q ∣ n
  · rw [if_pos ⟨hd, hq0⟩, if_neg (not_not.2 hd), sub_self]
  · rw [if_neg (fun H => hd H.1), if_pos hd, sub_zero]

/-- The sieve condition: for `N = n + h ≥ 1`, `n ≥ 1`, no prime `≤ w` divides `n` iff `(N, |h|) = 1` and no prime
of `PP` divides `n`. -/
theorem Bkey (h : ℤ) (w : ℝ) (hh : h ≠ 0) (hw : ((|h| : ℤ) : ℝ) < w) (n N : ℕ) (hn : n ≠ 0)
    (hnN : (n : ℤ) = (N : ℤ) - h) :
    (∀ p ∈ n.primeFactors, w < (p : ℝ)) ↔
      (Nat.Coprime N h.natAbs ∧ ∀ q ∈ DkPlan.PP w h, ¬ q ∣ n) := by
  have hw0 : 0 ≤ w := le_trans (Int.cast_nonneg (abs_nonneg h)) hw.le
  have habs : ((h.natAbs : ℕ) : ℝ) = ((|h| : ℤ) : ℝ) := Nat.cast_natAbs h
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · apply Nat.coprime_of_dvd
      intro p hp hpN hph
      have hph' : (p : ℤ) ∣ h := Int.natCast_dvd.2 hph
      have hpN' : (p : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 hpN
      have hpn : p ∣ n := by
        have h1 : (p : ℤ) ∣ (n : ℤ) := by
          rw [hnN]
          exact dvd_sub hpN' hph'
        exact Int.natCast_dvd_natCast.1 h1
      have hlt := H p (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)
      have hle : p ≤ h.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hh) hph
      have hle' : (p : ℝ) ≤ ((|h| : ℤ) : ℝ) := by
        rw [← habs]
        exact_mod_cast hle
      linarith
    · intro q hq hqn
      obtain ⟨⟨_, hqw⟩, hqp, _⟩ := mem_PP.1 hq
      have hlt := H q (Nat.mem_primeFactors.2 ⟨hqp, hqn, hn⟩)
      have hle : (q : ℝ) ≤ w := (Nat.le_floor_iff hw0).1 hqw
      linarith
  · rintro ⟨hc, hq⟩ p hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.1 hp
    by_contra hlt
    have hle : (p : ℝ) ≤ w := not_lt.1 hlt
    have hpw : p ≤ ⌊w⌋₊ := (Nat.le_floor_iff hw0).2 hle
    by_cases hph : (p : ℤ) ∣ h
    · have hpN : p ∣ N := by
        have h1 : (p : ℤ) ∣ (N : ℤ) := by
          have h2 : (N : ℤ) = (n : ℤ) + h := by
            rw [hnN]
            ring
          rw [h2]
          exact dvd_add (Int.natCast_dvd_natCast.2 hpn) hph
        exact Int.natCast_dvd_natCast.1 h1
      have hph' : p ∣ h.natAbs := Int.natCast_dvd.1 hph
      exact (Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hpp, hpN, hph'⟩) hc
    · exact hq p (mem_PP.2 ⟨⟨hpp.one_le, hpw⟩, hpp, hph⟩) hpn

theorem Lw_eq (h : ℤ) (w : ℝ) (hh : h ≠ 0) (hw : ((|h| : ℤ) : ℝ) < w) (n N : ℕ) (hn : n ≠ 0)
    (hnN : (n : ℤ) = (N : ℤ) - h) :
    ((DkModel.Lw w n : ℝ) : ℂ) = ((DkModel.cZ w : ℝ) : ℂ) *
      (if Nat.Coprime N h.natAbs then (1 : ℂ) else 0) *
        ∑ e ∈ (DkPlan.Pw w h).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) * fB n e := by
  rw [sum_fB]
  have hk := Bkey h w hh hw n N hn hnN
  unfold DkModel.Lw
  by_cases c1 : Nat.Coprime N h.natAbs
  · by_cases c2 : ∀ q ∈ DkPlan.PP w h, ¬ q ∣ n
    · rw [if_pos (hk.2 ⟨c1, c2⟩), if_pos c1, if_pos c2]
      push_cast
      ring
    · rw [if_neg (fun H => c2 (hk.1 H).2), if_pos c1, if_neg c2]
      push_cast
      ring
  · rw [if_neg (fun H => c1 (hk.1 H).1), if_neg c1]
    push_cast
    ring

/-- Reindexing `N = n + h`; the terms with `n + h ≤ 0` vanish. -/
theorem reindex (k : ℕ) (h : ℤ) (x w : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((DkModel.Lw w n : ℝ) : ℂ) * DkModel.atInt (Titch.dk k) ((n : ℤ) + h) =
      ∑ N ∈ DkPlan.Ival x h, ((DkModel.Lw w ((N : ℤ) - h).toNat : ℝ) : ℂ) * Titch.dk k N := by
  have hfilt : ∑ n ∈ Icc 1 ⌊x⌋₊, ((DkModel.Lw w n : ℝ) : ℂ) * DkModel.atInt (Titch.dk k) ((n : ℤ) + h) =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + h),
        ((DkModel.Lw w n : ℝ) : ℂ) * DkModel.atInt (Titch.dk k) ((n : ℤ) + h) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp : 0 < (n : ℤ) + h
    · rw [if_pos hp]
    · rw [if_neg hp]
      unfold DkModel.atInt
      rw [if_neg hp, mul_zero]
  rw [hfilt]
  apply Finset.sum_nbij' (fun n : ℕ => ((n : ℤ) + h).toNat) (fun N : ℕ => ((N : ℤ) - h).toNat)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    unfold DkPlan.Ival
    simp only [Finset.mem_Ioc]
    omega
  · intro N hN
    unfold DkPlan.Ival at hN
    simp only [Finset.mem_Ioc] at hN
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    omega
  · intro N hN
    unfold DkPlan.Ival at hN
    simp only [Finset.mem_Ioc] at hN
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have e1 : (((((n : ℤ) + h).toNat : ℕ) : ℤ) - h).toNat = n := by omega
    rw [e1]
    unfold DkModel.atInt
    rw [if_pos hn.2]

/-- (S0): the left side is `cZ ∑_{e ∣ P} μ(e) A(e)`. -/
theorem stepB (k : ℕ) (h : ℤ) (x w : ℝ) (hh : h ≠ 0) (hw : ((|h| : ℤ) : ℝ) < w) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((DkModel.Lw w n : ℝ) : ℂ) * DkModel.atInt (Titch.dk k) ((n : ℤ) + h) =
      ((DkModel.cZ w : ℝ) : ℂ) * ∑ e ∈ (DkPlan.Pw w h).divisors,
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.Ae k h x e := by
  rw [reindex]
  have hA : ∀ e ∈ (DkPlan.Pw w h).divisors,
      ((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.Ae k h x e =
        ∑ N ∈ DkPlan.Ival x h, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          (if Nat.Coprime N h.natAbs ∧ (e : ℤ) ∣ (N : ℤ) - h then Titch.dk k N else 0) := by
    intro e _
    unfold DkPlan.Ae
    rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_congr rfl hA, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro N hN
  have hN' := hN
  unfold DkPlan.Ival at hN'
  simp only [Finset.mem_Ioc] at hN'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ((N : ℤ) - h).toNat := ⟨_, rfl⟩
  have hnN : (n : ℤ) = (N : ℤ) - h := by
    rw [hn]
    omega
  have hn0 : n ≠ 0 := by omega
  rw [← hn]
  have hterm : ∀ e ∈ (DkPlan.Pw w h).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
      (if Nat.Coprime N h.natAbs ∧ (e : ℤ) ∣ (N : ℤ) - h then Titch.dk k N else 0) =
      (if Nat.Coprime N h.natAbs then (1 : ℂ) else 0) * Titch.dk k N *
        (((ArithmeticFunction.moebius e : ℤ) : ℂ) * fB n e) := by
    intro e he
    have he0 : e ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors he)
    have hdiv : ((e : ℤ) ∣ (N : ℤ) - h) ↔ e ∣ n := by
      rw [← hnN]
      exact Int.natCast_dvd_natCast
    rw [fB_apply]
    by_cases c1 : Nat.Coprime N h.natAbs
    · by_cases c2 : e ∣ n
      · rw [if_pos ⟨c1, hdiv.2 c2⟩, if_pos c1, if_pos ⟨c2, he0⟩]
        ring
      · rw [if_neg (fun H => c2 (hdiv.1 H.2)), if_pos c1, if_neg (fun H => c2 H.1)]
        ring
    · rw [if_neg (fun H => c1 H.1), if_neg c1]
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Lw_eq h w hh hw n N hn0 hnN]
  ring

/-- Splitting at `E`. -/
theorem split_at (s : Finset ℕ) (E : ℝ) (a b : ℕ → ℂ) :
    ∑ e ∈ s.filter (fun e : ℕ => (e : ℝ) ≤ E), (a e - b e) +
        ∑ e ∈ s.filter (fun e : ℕ => E < (e : ℝ)), a e -
        ∑ e ∈ s.filter (fun e : ℕ => E < (e : ℝ)), b e =
      ∑ e ∈ s, a e - ∑ e ∈ s, b e := by
  have hf : s.filter (fun e : ℕ => E < (e : ℝ)) = s.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E) := by
    apply Finset.filter_congr
    intro e _
    exact not_le.symm
  have h1 : ∑ e ∈ s.filter (fun e : ℕ => (e : ℝ) ≤ E), a e +
      ∑ e ∈ s.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E), a e = ∑ e ∈ s, a e :=
    Finset.sum_filter_add_sum_filter_not s (fun e : ℕ => (e : ℝ) ≤ E) a
  have h2 : ∑ e ∈ s.filter (fun e : ℕ => (e : ℝ) ≤ E), b e +
      ∑ e ∈ s.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E), b e = ∑ e ∈ s, b e :=
    Finset.sum_filter_add_sum_filter_not s (fun e : ℕ => (e : ℝ) ≤ E) b
  rw [hf, Finset.sum_sub_distrib, ← h1, ← h2]
  ring

/-- `DkPlan.Sieve`. -/
theorem sieve : DkPlan.Sieve := by
  intro k h x w E hh hw
  rw [stepB k h x w hh hw, stepC k h x w]
  have hD : ∀ e : ℕ, ((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.De k h x e =
      ((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.Ae k h x e -
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.Be k h x e / (Nat.totient e : ℂ) := by
    intro e
    unfold DkPlan.De
    ring
  simp only [hD]
  rw [split_at]
  ring

end Sieve1344
