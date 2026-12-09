import OmFinalPlan
import CramerPlan

/-!
# Proof of `OmFinalPlan.R2` from `CramerPlan.PrimePowers`

`theorem r2_of (hPP : CramerPlan.PrimePowers) : OmFinalPlan.R2`; submit with `--uses <CramerPlan.PrimePowers>`.
Fresh namespace `Om1634R2`; imports the frozen plan file and the frozen `CramerPlan` (the frozen file of the used
node) only.

Route. Split the non-prime `n ∈ (⌊X⌋, ⌊2X⌋]` by parity. Pointwise `r^{Ω(N)} ≤ N^{3/5}` (`N ≥ 1`) and
`≤ N^{2/5}` (`N` odd), for `0 ≤ r ≤ 3/2` (`omegaPow`, from unit's `Pre1630P.omegaPow`, restated here).
Odd `n`: `n + 2` is odd, so the part is `≤ (4X)^{2/5} ∑_{n ≤ ⌊2X⌋, n not prime} Λ(n) ≤ (4X)^{2/5} · 2 (2X)^{1/2} log(2X)`
(`CramerPlan.PrimePowers`). Even `n` with `Λ(n) ≠ 0`: `n = 2^k`, a divisor of `2^K`, `K = Nat.log 2 ⌊2X⌋`, so
`∑ Λ(n) ≤ ∑_{d ∣ 2^K} Λ(d) = log 2^K ≤ log ⌊2X⌋` and the part is `≤ (4X)^{3/5} log(2X)`. With `Z = 4X`:
total `≤ 3 Z^{9/10} log Z` and `(log Z)² ≤ 400 Z^{1/10}` give total `≤ 4800 X / log X` for `X ≥ 2`.
-/

namespace Om1634R2

open Finset

/-! ## The pointwise bound (restated from unit, `Pre1630P.omegaPow`) -/

/-- `3/2 ≤ b^{θ}` from `(3/2)^5 ≤ b^{5θ}`, with `5θ` a natural number. -/
theorem three_halves_le (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (h : (3 / 2 : ℝ) ^ 5 ≤ b ^ n) :
    (3 / 2 : ℝ) ≤ b ^ ((n : ℝ) / 5) := by
  have hpos : 0 ≤ b ^ ((n : ℝ) / 5) := Real.rpow_nonneg hb _
  apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hpos
  rw [← Real.rpow_natCast (b ^ ((n : ℝ) / 5)) 5, ← Real.rpow_mul hb]
  have : (n : ℝ) / 5 * ((5 : ℕ) : ℝ) = (n : ℝ) := by push_cast; ring
  rw [this, Real.rpow_natCast]
  exact h

theorem base35 (p : ℕ) (hp : p.Prime) : (3 / 2 : ℝ) ≤ (p : ℝ) ^ (3 / 5 : ℝ) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have := three_halves_le (p : ℝ) (by positivity) 3 (by
    calc (3 / 2 : ℝ) ^ 5 ≤ 2 ^ 3 := by norm_num
      _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3)
  simpa using this

theorem base25 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) : (3 / 2 : ℝ) ≤ (p : ℝ) ^ (2 / 5 : ℝ) := by
  have h3 : (3 : ℝ) ≤ p := by
    have := hp.two_le
    have : 3 ≤ p := by omega
    exact_mod_cast this
  have := three_halves_le (p : ℝ) (by positivity) 2 (by
    calc (3 / 2 : ℝ) ^ 5 ≤ 3 ^ 2 := by norm_num
      _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2)
  simpa using this

/-- The induction: if `3/2 ≤ p^θ` for every prime `p` with `Q p`, then `(3/2)^{Ω(N)} ≤ N^θ` for every `N ≥ 1` all of
whose prime factors satisfy `Q`. -/
theorem induct (θ : ℝ) (Q : ℕ → Prop) (hQ : ∀ p : ℕ, p.Prime → Q p → (3 / 2 : ℝ) ≤ (p : ℝ) ^ θ) :
    ∀ N : ℕ, 1 ≤ N → (∀ p : ℕ, p.Prime → p ∣ N → Q p) →
      (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors N ≤ (N : ℝ) ^ θ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN hdiv
    rcases Nat.lt_or_ge N 2 with hlt | hge
    · have : N = 1 := by omega
      subst this
      simp
    · have hN1 : N ≠ 1 := by omega
      set p := N.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime hN1
      have hpd : p ∣ N := Nat.minFac_dvd N
      set m := N / p with hmdef
      have hNm : N = p * m := (Nat.mul_div_cancel' hpd).symm
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hNm; omega
        · exact h0
      have hmlt : m < N := by
        rw [hmdef]; exact Nat.div_lt_self (by omega) hp.one_lt
      have ihm := ih m hmlt hm1 (fun q hq hqd => hdiv q hq (hqd.trans ⟨p, by rw [hNm]; ring⟩))
      have hpQ := hQ p hp (hdiv p hp hpd)
      have hOm : ArithmeticFunction.cardFactors N = 1 + ArithmeticFunction.cardFactors m := by
        rw [hNm, ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega), ArithmeticFunction.cardFactors_apply_prime hp]
      rw [hOm, pow_add, pow_one, hNm]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul hpQ ihm (by positivity) (by positivity)

/-- (R2, pointwise) `r^{Ω(N)} ≤ N^{3/5}` for `N ≥ 1`, `≤ N^{2/5}` for odd `N`, `0 ≤ r ≤ 3/2`, stated inline
(ingredient of the plan's `R2`). -/
theorem omegaPow (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 3 / 2) (N : ℕ) (hN : 1 ≤ N) :
    r ^ ArithmeticFunction.cardFactors N ≤ (N : ℝ) ^ (3 / 5 : ℝ) ∧
    (Odd N → r ^ ArithmeticFunction.cardFactors N ≤ (N : ℝ) ^ (2 / 5 : ℝ)) := by
  have hle : r ^ ArithmeticFunction.cardFactors N ≤ (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors N :=
    pow_le_pow_left₀ hr0 hr1 _
  refine ⟨hle.trans (induct (3 / 5) (fun _ => True) (fun p hp _ => base35 p hp) N hN (fun _ _ _ => trivial)), ?_⟩
  intro hodd
  refine hle.trans (induct (2 / 5) (fun p => p ≠ 2) (fun p hp h2 => base25 p hp h2) N hN ?_)
  intro p hp hpd h2
  subst h2
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpd)

/-! ## The powers of 2 -/

theorem even_primePow (n : ℕ) (he : Even n) (hΛ : ArithmeticFunction.vonMangoldt n ≠ 0) :
    ∃ k : ℕ, n = 2 ^ k := by
  rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hΛ
  obtain ⟨p, k, hp, hk, rfl⟩ := hΛ
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have h2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp he)
  have : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').mp h2).symm
  exact ⟨k, by rw [this]⟩

theorem even_sum_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ (Icc 1 M).filter (fun n : ℕ => Even n), ArithmeticFunction.vonMangoldt n ≤ Real.log M := by
  set K := Nat.log 2 M with hK
  have hpow : 2 ^ K ≤ M := Nat.pow_log_le_self 2 (by omega)
  calc ∑ n ∈ (Icc 1 M).filter (fun n : ℕ => Even n), ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ ((Icc 1 M).filter (fun n : ℕ => Even n)).filter
          (fun n => ArithmeticFunction.vonMangoldt n ≠ 0), ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_filter_ne_zero]
    _ ≤ ∑ d ∈ (2 ^ K).divisors, ArithmeticFunction.vonMangoldt d := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
          obtain ⟨⟨⟨h1, hnM⟩, he⟩, hΛ⟩ := hn
          obtain ⟨k, rfl⟩ := even_primePow n he hΛ
          rw [Nat.mem_divisors]
          refine ⟨pow_dvd_pow 2 ?_, by positivity⟩
          exact Nat.le_log_of_pow_le (by norm_num) hnM
        · intro d _ _
          exact ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log ((2 ^ K : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log M := Real.log_le_log (by positivity) (by exact_mod_cast hpow)

/-! ## `R2` -/

theorem log_sq_le (Z : ℝ) (hZ : 1 ≤ Z) : Real.log Z ^ 2 ≤ 400 * Z ^ (1 / 10 : ℝ) := by
  have h := Real.log_le_rpow_div (x := Z) (ε := 1 / 20) (by linarith) (by norm_num)
  have h0 : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have e : Z ^ (1 / 10 : ℝ) = (Z ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [e]
  have h20 : Real.log Z ≤ 20 * Z ^ (1 / 20 : ℝ) := by
    rw [div_eq_mul_inv] at h
    norm_num at h
    linarith
  nlinarith

/-- `OmFinalPlan.R2` from `CramerPlan.PrimePowers`, with `C = 4800` and `X0 = 2`. -/
theorem r2_of (hPP : CramerPlan.PrimePowers) : OmFinalPlan.R2 := by
  refine ⟨4800, 2, ?_⟩
  intro X hX r hr0 hr
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  set M := ⌊2 * X⌋₊ with hM
  have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hMle : (M : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  set S := (Ioc ⌊X⌋₊ M).filter (fun n : ℕ => ¬ n.Prime) with hS
  set Z := 4 * X with hZ
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  have hlogZ0 : 0 ≤ Real.log Z := Real.log_nonneg hZ1
  have hlogM : Real.log (M : ℝ) ≤ Real.log Z :=
    Real.log_le_log (by exact_mod_cast hM1) (by linarith)
  have hn2 : ∀ n ∈ S, ((n + 2 : ℕ) : ℝ) ≤ Z := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_Ioc] at hn
    have : (n : ℝ) ≤ M := by exact_mod_cast hn.1.2
    push_cast
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun n : ℕ => Even n)
    (fun n => ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2))
  -- the even part
  have hEv : ∑ n ∈ S.filter (fun n : ℕ => Even n),
      ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
      Z ^ (3 / 5 : ℝ) * Real.log Z := by
    have hpt : ∀ n ∈ S.filter (fun n : ℕ => Even n),
        ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
        ArithmeticFunction.vonMangoldt n * Z ^ (3 / 5 : ℝ) := by
      intro n hn
      have hnS := (Finset.mem_filter.mp hn).1
      apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
      exact ((omegaPow r hr0.le hr (n + 2) (by omega)).1).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hn2 n hnS) (by norm_num))
    have hsub : S.filter (fun n : ℕ => Even n) ⊆ (Icc 1 M).filter (fun n : ℕ => Even n) := by
      intro n hn
      rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Ioc] at hn
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hn.1.1.2⟩, hn.2⟩
    calc _ ≤ ∑ n ∈ S.filter (fun n : ℕ => Even n), ArithmeticFunction.vonMangoldt n * Z ^ (3 / 5 : ℝ) :=
          Finset.sum_le_sum hpt
      _ = Z ^ (3 / 5 : ℝ) * ∑ n ∈ S.filter (fun n : ℕ => Even n), ArithmeticFunction.vonMangoldt n := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          ring
      _ ≤ Z ^ (3 / 5 : ℝ) * ∑ n ∈ (Icc 1 M).filter (fun n : ℕ => Even n), ArithmeticFunction.vonMangoldt n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (Real.rpow_nonneg hZ0.le _)
      _ ≤ Z ^ (3 / 5 : ℝ) * Real.log Z :=
          mul_le_mul_of_nonneg_left ((even_sum_le M hM1).trans hlogM) (Real.rpow_nonneg hZ0.le _)
  -- the odd part
  have hOd : ∑ n ∈ S.filter (fun n : ℕ => ¬ Even n),
      ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
      Z ^ (2 / 5 : ℝ) * (2 * Z ^ (1 / 2 : ℝ) * Real.log Z) := by
    have hpt : ∀ n ∈ S.filter (fun n : ℕ => ¬ Even n),
        ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
        ArithmeticFunction.vonMangoldt n * Z ^ (2 / 5 : ℝ) := by
      intro n hn
      have hnS := (Finset.mem_filter.mp hn).1
      have hodd : Odd (n + 2) := (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hn).2).add_even even_two
      apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
      exact ((omegaPow r hr0.le hr (n + 2) (by omega)).2 hodd).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hn2 n hnS) (by norm_num))
    have hsub : S.filter (fun n : ℕ => ¬ Even n) ⊆ (Icc 1 M).filter (fun n : ℕ => ¬ n.Prime) := by
      intro n hn
      rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Ioc] at hn
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hn.1.1.2⟩, hn.1.2⟩
    have hPPM := hPP M
    have hsq : (M : ℝ) ^ (1 / 2 : ℝ) ≤ Z ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)
    calc _ ≤ ∑ n ∈ S.filter (fun n : ℕ => ¬ Even n), ArithmeticFunction.vonMangoldt n * Z ^ (2 / 5 : ℝ) :=
          Finset.sum_le_sum hpt
      _ = Z ^ (2 / 5 : ℝ) * ∑ n ∈ S.filter (fun n : ℕ => ¬ Even n), ArithmeticFunction.vonMangoldt n := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          ring
      _ ≤ Z ^ (2 / 5 : ℝ) * ∑ n ∈ (Icc 1 M).filter (fun n : ℕ => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (Real.rpow_nonneg hZ0.le _)
      _ ≤ Z ^ (2 / 5 : ℝ) * (2 * Z ^ (1 / 2 : ℝ) * Real.log Z) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hZ0.le _)
          refine hPPM.trans ?_
          have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
          have h2 : 0 ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          nlinarith [mul_le_mul hsq hlogM h1 (Real.rpow_nonneg hZ0.le _)]
  -- the numerics
  have h910 : Z ^ (3 / 5 : ℝ) ≤ Z ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
  have hmul : Z ^ (2 / 5 : ℝ) * Z ^ (1 / 2 : ℝ) = Z ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add hZ0]
    norm_num
  have hone : Z ^ (9 / 10 : ℝ) * Z ^ (1 / 10 : ℝ) = Z := by
    rw [← Real.rpow_add hZ0]
    norm_num
  have htot : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
      3 * Z ^ (9 / 10 : ℝ) * Real.log Z := by
    rw [← hsplit]
    have e : Z ^ (2 / 5 : ℝ) * (2 * Z ^ (1 / 2 : ℝ) * Real.log Z) =
        2 * (Z ^ (2 / 5 : ℝ) * Z ^ (1 / 2 : ℝ)) * Real.log Z := by ring
    rw [e, hmul] at hOd
    nlinarith [mul_le_mul_of_nonneg_right h910 hlogZ0]
  have hlogX : Real.log X ≤ Real.log Z := Real.log_le_log hX0 (by linarith)
  have hsqZ := log_sq_le Z hZ1
  have hZ9 : 0 ≤ Z ^ (9 / 10 : ℝ) := Real.rpow_nonneg hZ0.le _
  rw [le_div_iff₀ hL0]
  calc (∑ n ∈ S, ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2)) * Real.log X
      ≤ (3 * Z ^ (9 / 10 : ℝ) * Real.log Z) * Real.log Z :=
        mul_le_mul htot hlogX hL0.le (by positivity)
    _ = 3 * Z ^ (9 / 10 : ℝ) * Real.log Z ^ 2 := by ring
    _ ≤ 3 * Z ^ (9 / 10 : ℝ) * (400 * Z ^ (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqZ (by positivity)
    _ = 1200 * (Z ^ (9 / 10 : ℝ) * Z ^ (1 / 10 : ℝ)) := by ring
    _ = 4800 * X := by rw [hone, hZ]; ring

end Om1634R2
