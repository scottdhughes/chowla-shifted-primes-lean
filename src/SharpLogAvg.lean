import SharpAvg1551
import ModuliAuxClassical

/-!
# Probabilistic averaging for the sharp `x (log L) / L` lower bound (Proposition 4, second sentence)

For cutoffs `1 ≤ H0`, `H0 + 1 ≤ Q0` with `U = (⌊x⌋₊ + ν).toNat < (H0 + 1) * (Q0 + 1)`:
averaging over completely multiplicative `f : ℕ → {±1}` with `f(p) = 1` for `p ≤ H0` and `p > U`,
independent uniform signs `f(p) = ε_p` for `H0 < p ≤ Q0`, and `f(q) = sgn(Δ_q)` for `Q0 < q ≤ U`
produces a `Sharp.SignMult f` with
`∑_{Q0 < q ≤ U} |Δ_q| - M_a * √U * exp(2 √H0) ≤ ‖Sharp.cramDiff f w ν x‖`.
-/

namespace SharpLogAvg

open Finset SharpAvg1551

/-- The shifted Cramér weight indexed by `N = n + ν`. -/
noncomputable def aN (w : ℝ) (ν : ℤ) (x : ℝ) (N : ℕ) : ℝ :=
  if 1 ≤ (N : ℤ) - ν ∧ (N : ℤ) - ν ≤ (⌊x⌋₊ : ℤ) then
    weightCram w (((N : ℤ) - ν).toNat)
  else 0

/-- Primes in `(H0, Q0]`, where random signs `ε_p` are placed. -/
def midPrimes (H0 Q0 : ℕ) : Finset ℕ := (Icc (H0 + 1) Q0).filter Nat.Prime

/-- Primes in `(Q0, U]`, where `f(q) = sgn(Δ_q)` is chosen. -/
def hiPrimes (Q0 U : ℕ) : Finset ℕ := (Icc (Q0 + 1) U).filter Nat.Prime

/-- `Δ_q = ∑_{1 ≤ m ≤ H0} aN(m * q)`. -/
noncomputable def deltaQ (w : ℝ) (ν : ℤ) (x : ℝ) (H0 q : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 H0, aN w ν x (m * q)

@[simp] theorem mem_midPrimes {H0 Q0 p : ℕ} :
    p ∈ midPrimes H0 Q0 ↔ p.Prime ∧ H0 < p ∧ p ≤ Q0 := by
  simp only [midPrimes, mem_filter, mem_Icc, Nat.lt_iff_add_one_le]
  tauto

@[simp] theorem mem_hiPrimes {Q0 U q : ℕ} :
    q ∈ hiPrimes Q0 U ↔ q.Prime ∧ Q0 < q ∧ q ≤ U := by
  simp only [hiPrimes, mem_filter, mem_Icc, Nat.lt_iff_add_one_le]
  tauto

/-- Reindex `weighted (weightCram w) f ν x` by `N = n + ν ∈ [1, U]`. -/
theorem weighted_eq_sum_aN (w : ℝ) (f : ℕ → ℝ) (ν : ℤ) (x : ℝ) :
    weighted (weightCram w) f ν x =
      ∑ N ∈ Icc 1 ((⌊x⌋₊ : ℤ) + ν).toNat, aN w ν x N * f N := by
  classical
  let U : ℕ := ((⌊x⌋₊ : ℤ) + ν).toNat
  unfold weighted
  have hL : (∑ n ∈ Icc 1 ⌊x⌋₊, weightCram w n * atIntR f ((n : ℤ) + ν)) =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν), weightCram w n * atIntR f ((n : ℤ) + ν) := by
    symm
    refine Finset.sum_filter_of_ne (fun n _ hne => ?_)
    by_contra h
    exact hne (by simp [atIntR, h])
  have hR : (∑ N ∈ Icc 1 U, aN w ν x N * f N) =
      ∑ N ∈ (Icc 1 U).filter (fun N : ℕ => 1 ≤ (N : ℤ) - ν ∧ (N : ℤ) - ν ≤ (⌊x⌋₊ : ℤ)),
        aN w ν x N * f N := by
    symm
    refine Finset.sum_filter_of_ne (fun N _ hne => ?_)
    by_contra h
    exact hne (by unfold aN; rw [ite_eq_right h, zero_mul])
  change (∑ n ∈ Icc 1 ⌊x⌋₊, weightCram w n * atIntR f ((n : ℤ) + ν)) =
    ∑ N ∈ Icc 1 U, aN w ν x N * f N
  rw [hL, hR]
  refine Finset.sum_bij (fun n _ => ((n : ℤ) + ν).toNat) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnI, hpos⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnx⟩ := mem_Icc.mp hnI
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by dsimp [U]; omega⟩, ?_⟩
    have hcast : ((((n : ℤ) + ν).toNat : ℕ) : ℤ) = (n : ℤ) + ν := Int.toNat_of_nonneg hpos.le
    rw [hcast]
    omega
  · intro n1 hn1 n2 hn2 heq
    have h1 := (mem_filter.mp hn1).2
    have h2 := (mem_filter.mp hn2).2
    have hc1 : ((((n1 : ℤ) + ν).toNat : ℕ) : ℤ) = (n1 : ℤ) + ν := Int.toNat_of_nonneg h1.le
    have hc2 : ((((n2 : ℤ) + ν).toNat : ℕ) : ℤ) = (n2 : ℤ) + ν := Int.toNat_of_nonneg h2.le
    have hheq : ((((n1 : ℤ) + ν).toNat : ℕ) : ℤ) = ((((n2 : ℤ) + ν).toNat : ℕ) : ℤ) := by
      exact_mod_cast heq
    omega
  · intro N hN
    obtain ⟨hNI, hlo, hhi⟩ := mem_filter.mp hN
    obtain ⟨hN1, _⟩ := mem_Icc.mp hNI
    refine ⟨((N : ℤ) - ν).toNat, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · have hcast : ((((N : ℤ) - ν).toNat : ℕ) : ℤ) = (N : ℤ) - ν :=
        Int.toNat_of_nonneg (by omega)
      rw [hcast]
      omega
    · have hcast : ((((N : ℤ) - ν).toNat : ℕ) : ℤ) = (N : ℤ) - ν :=
        Int.toNat_of_nonneg (by omega)
      rw [hcast]
      have : (N : ℤ) - ν + ν = (N : ℤ) := by ring
      rw [this, Int.toNat_natCast]
  · intro n hn
    obtain ⟨hnI, hpos⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnx⟩ := mem_Icc.mp hnI
    have hcast : ((((n : ℤ) + ν).toNat : ℕ) : ℤ) = (n : ℤ) + ν := Int.toNat_of_nonneg hpos.le
    have hsub : ((((n : ℤ) + ν).toNat : ℕ) : ℤ) - ν = (n : ℤ) := by rw [hcast]; ring
    simp only [atIntR, ite_eq_left hpos, aN, hsub]
    have hcond : (1 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (⌊x⌋₊ : ℤ) := by omega
    rw [ite_eq_left hcond, Int.toNat_natCast]

/-- Elementary telescoping bound `∑_{n=1}^H 1/√n ≤ 2 √H`. -/
theorem sum_inv_sqrt_le (H : ℕ) :
    (∑ n ∈ Icc 1 H, (1 : ℝ) / Real.sqrt (n : ℝ)) ≤ 2 * Real.sqrt (H : ℝ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [show Icc 1 (H + 1) = insert (H + 1) (Icc 1 H) by
      ext k; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((H + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((H + 1 : ℕ) : ℝ) - Real.sqrt (H : ℝ)) := by
      have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
      have hH1 : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := by positivity
      have hs1 : 0 < Real.sqrt ((H + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hH1
      have hs0 : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
      have hsle : Real.sqrt (H : ℝ) ≤ Real.sqrt ((H + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ H)
      have hdiff : Real.sqrt ((H + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (H : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hH1.le, Real.sq_sqrt hH0]
        push_cast; ring
      have hmul : (Real.sqrt ((H + 1 : ℕ) : ℝ) + Real.sqrt (H : ℝ)) *
          (Real.sqrt ((H + 1 : ℕ) : ℝ) - Real.sqrt (H : ℝ)) = 1 := by linarith
      rw [div_le_iff₀ hs1]
      have h2 : Real.sqrt ((H + 1 : ℕ) : ℝ) + Real.sqrt (H : ℝ) ≤
          2 * Real.sqrt ((H + 1 : ℕ) : ℝ) := by linarith
      have hnn : 0 ≤ Real.sqrt ((H + 1 : ℕ) : ℝ) - Real.sqrt (H : ℝ) := by linarith
      nlinarith
    linarith

/-- Odd-exponent prime factors of `N`. -/
def oddPart (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun p => Odd (N.factorization p))

/-- Square-root part of `N`. -/
def sqRootPart (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2)

theorem oddPart_mul_sq {N : ℕ} (hN : N ≠ 0) :
    (∏ p ∈ oddPart N, p) * (sqRootPart N) ^ 2 = N := by
  classical
  have h1 : (∏ p ∈ oddPart N, p) = ∏ p ∈ N.primeFactors, p ^ (N.factorization p % 2) := by
    rw [oddPart, Finset.prod_filter]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rcases Nat.even_or_odd (N.factorization p) with he | ho
    · have hnot : ¬ Odd (N.factorization p) := Nat.not_odd_iff_even.mpr he
      have hmod : N.factorization p % 2 = 0 := Nat.even_iff.mp he
      simp [hnot, hmod]
    · have hmod : N.factorization p % 2 = 1 := Nat.odd_iff.mp ho
      simp [ho, hmod]
  have h2 : (sqRootPart N) ^ 2 = ∏ p ∈ N.primeFactors, p ^ (2 * (N.factorization p / 2)) := by
    rw [sqRootPart, ← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← pow_mul, Nat.mul_comm]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  have h3 : (∏ p ∈ N.primeFactors, p ^ (N.factorization p % 2) * p ^ (2 * (N.factorization p / 2))) =
      ∏ p ∈ N.primeFactors, p ^ (N.factorization p) := by
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← pow_add, Nat.add_comm, Nat.div_add_mod]
  rw [h3, ← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hN

theorem sqRootPart_pos {N : ℕ} : 0 < sqRootPart N := by
  unfold sqRootPart
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- Smooth-times-square numbers: no prime factor in `hiPrimes Q0 U` and even valuation on `midPrimes H0 Q0`. -/
def badSet (H0 Q0 U : ℕ) : Finset ℕ :=
  (Icc 1 U).filter (fun N =>
    (∀ q ∈ hiPrimes Q0 U, ¬ q ∣ N) ∧ ∀ p ∈ midPrimes H0 Q0, Even (N.factorization p))

theorem badSet_card_le (H0 Q0 U : ℕ) :
    ((badSet H0 Q0 U).card : ℝ) ≤ Real.sqrt (U : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ)) := by
  classical
  let P0 := smallPrimes H0
  let target : Finset (Σ _ : Finset ℕ, ℕ) :=
    P0.powerset.sigma (fun T => Icc 1 (Nat.sqrt (U / ∏ p ∈ T, p)))
  have hcard : (badSet H0 Q0 U).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun N => ⟨oddPart N, sqRootPart N⟩) ?_ ?_
    · intro N hN
      obtain ⟨hNI, hnoHi, hmidEven⟩ := mem_filter.mp hN
      obtain ⟨hN1, hNU⟩ := mem_Icc.mp hNI
      have hN0 : N ≠ 0 := by omega
      have hsub : oddPart N ⊆ P0 := by
        intro p hp
        obtain ⟨hpF, hpOdd⟩ := mem_filter.mp hp
        have hprime := Nat.prime_of_mem_primeFactors hpF
        have hpdvd := Nat.dvd_of_mem_primeFactors hpF
        have hpU : p ≤ U := (Nat.le_of_dvd (by omega) hpdvd).trans hNU
        have hnotHi : ¬ Q0 < p := fun hgt =>
          hnoHi p (mem_hiPrimes.mpr ⟨hprime, hgt, hpU⟩) hpdvd
        have hnotMid : ¬ H0 < p := fun hgt =>
          (Nat.not_even_iff_odd.mpr hpOdd) (hmidEven p (mem_midPrimes.mpr ⟨hprime, hgt, by omega⟩))
        exact mem_smallPrimes.mpr ⟨hprime, by omega⟩
      have hprodPos : 0 < ∏ p ∈ oddPart N, p := by
        apply Finset.prod_pos
        intro p hp
        exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
      have hmul : (∏ p ∈ oddPart N, p) * (sqRootPart N) ^ 2 = N := oddPart_mul_sq hN0
      have hsqLe : sqRootPart N * sqRootPart N ≤ U / ∏ p ∈ oddPart N, p := by
        rw [Nat.le_div_iff_mul_le hprodPos, Nat.mul_comm]
        rw [← pow_two, hmul]
        exact hNU
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr hsub,
        mem_Icc.mpr ⟨sqRootPart_pos, Nat.le_sqrt.mpr hsqLe⟩⟩
    · intro N1 hN1 N2 hN2 heq
      have hN10 : N1 ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hN1).1).1; omega
      have hN20 : N2 ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hN2).1).1; omega
      have h1 : oddPart N1 = oddPart N2 := congrArg Sigma.fst heq
      have h2 : sqRootPart N1 = sqRootPart N2 := by
        have := congrArg Sigma.snd heq
        simpa using this
      rw [← oddPart_mul_sq hN10, ← oddPart_mul_sq hN20, h1, h2]
  have htarget : (target.card : ℝ) =
      ∑ T ∈ P0.powerset, (Nat.sqrt (U / ∏ p ∈ T, p) : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [Nat.card_Icc]
    simp
  have hterm : ∀ T ∈ P0.powerset,
      (Nat.sqrt (U / ∏ p ∈ T, p) : ℝ) ≤
        Real.sqrt (U : ℝ) * ∏ p ∈ T, ((1 : ℝ) / Real.sqrt (p : ℝ)) := by
    intro T hT
    have hTsub := Finset.mem_powerset.mp hT
    have hprodPos : (0 : ℝ) < ((∏ p ∈ T, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun p hp => (mem_smallPrimes.mp (hTsub hp)).1.pos)
    have h1 : (Nat.sqrt (U / ∏ p ∈ T, p) : ℝ) ≤ Real.sqrt ((U / ∏ p ∈ T, p : ℕ) : ℝ) :=
      ModuliAux.nat_sqrt_cast_le_real_sqrt _
    have h2 : ((U / ∏ p ∈ T, p : ℕ) : ℝ) ≤ (U : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) :=
      Nat.cast_div_le
    have h3 : Real.sqrt ((U : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) =
        Real.sqrt (U : ℝ) * ∏ p ∈ T, ((1 : ℝ) / Real.sqrt (p : ℝ)) := by
      rw [Real.sqrt_div (Nat.cast_nonneg U), Nat.cast_prod,
        Real.sqrt_prod T (fun p _ => Nat.cast_nonneg p), div_eq_mul_inv,
        ← Finset.prod_inv_distrib]
      congr 1
      refine Finset.prod_congr rfl (fun p _ => by rw [one_div])
    exact h1.trans ((Real.sqrt_le_sqrt h2).trans h3.le)
  have hsum : (∑ T ∈ P0.powerset, (Nat.sqrt (U / ∏ p ∈ T, p) : ℝ)) ≤
      Real.sqrt (U : ℝ) * ∏ p ∈ P0, (1 + (1 : ℝ) / Real.sqrt (p : ℝ)) := by
    calc
      (∑ T ∈ P0.powerset, (Nat.sqrt (U / ∏ p ∈ T, p) : ℝ))
          ≤ ∑ T ∈ P0.powerset, Real.sqrt (U : ℝ) * ∏ p ∈ T, ((1 : ℝ) / Real.sqrt (p : ℝ)) :=
        Finset.sum_le_sum hterm
      _ = Real.sqrt (U : ℝ) * ∑ T ∈ P0.powerset, ∏ p ∈ T, ((1 : ℝ) / Real.sqrt (p : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
      _ = Real.sqrt (U : ℝ) * ∏ p ∈ P0, (1 + (1 : ℝ) / Real.sqrt (p : ℝ)) := by
        rw [Finset.prod_one_add]
  have hprod : (∏ p ∈ P0, (1 + (1 : ℝ) / Real.sqrt (p : ℝ))) ≤
      Real.exp (2 * Real.sqrt (H0 : ℝ)) := by
    calc
      (∏ p ∈ P0, (1 + (1 : ℝ) / Real.sqrt (p : ℝ)))
          ≤ ∏ p ∈ P0, Real.exp ((1 : ℝ) / Real.sqrt (p : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p _ => ?_)
        linarith [Real.add_one_le_exp ((1 : ℝ) / Real.sqrt (p : ℝ))]
      _ = Real.exp (∑ p ∈ P0, (1 : ℝ) / Real.sqrt (p : ℝ)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ n ∈ Icc 1 H0, (1 : ℝ) / Real.sqrt (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => by positivity)
        intro p hp
        have hp' := mem_smallPrimes.mp hp
        exact mem_Icc.mpr ⟨hp'.1.one_le, hp'.2⟩
      _ ≤ Real.exp (2 * Real.sqrt (H0 : ℝ)) := Real.exp_le_exp.mpr (sum_inv_sqrt_le H0)
  have hcardR : ((badSet H0 Q0 U).card : ℝ) ≤ (target.card : ℝ) := by exact_mod_cast hcard
  calc
    ((badSet H0 Q0 U).card : ℝ) ≤ (target.card : ℝ) := hcardR
    _ = ∑ T ∈ P0.powerset, (Nat.sqrt (U / ∏ p ∈ T, p) : ℝ) := htarget
    _ ≤ Real.sqrt (U : ℝ) * ∏ p ∈ P0, (1 + (1 : ℝ) / Real.sqrt (p : ℝ)) := hsum
    _ ≤ Real.sqrt (U : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)

/-- Unique factorization of numbers `N ∈ [1, U]` divisible by some `q ∈ hiPrimes Q0 U` when
`U < (H0 + 1) * (Q0 + 1)` and `H0 + 1 ≤ Q0`. -/
lemma unique_hiPrime_factor {H0 Q0 U N q1 q2 : ℕ}
    (hHQ : H0 + 1 ≤ Q0) (hU : U < (H0 + 1) * (Q0 + 1))
    (hN1 : 1 ≤ N) (hNU : N ≤ U)
    (hq1 : q1 ∈ hiPrimes Q0 U) (hq2 : q2 ∈ hiPrimes Q0 U)
    (hd1 : q1 ∣ N) (hd2 : q2 ∣ N) : q1 = q2 := by
  by_contra hne
  obtain ⟨hp1, hgt1, _⟩ := mem_hiPrimes.mp hq1
  obtain ⟨hp2, hgt2, _⟩ := mem_hiPrimes.mp hq2
  have hcop : Nat.Coprime q1 q2 := (Nat.coprime_primes hp1 hp2).mpr hne
  have hmul : q1 * q2 ∣ N := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hle : q1 * q2 ≤ N := Nat.le_of_dvd (by omega) hmul
  have h1 : (Q0 + 1) * (Q0 + 1) ≤ q1 * q2 := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (H0 + 1) * (Q0 + 1) ≤ (Q0 + 1) * (Q0 + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The chosen signs on `hiPrimes Q0 U`. -/
noncomputable def hiSigns (w : ℝ) (ν : ℤ) (x : ℝ) (H0 Q0 U : ℕ) (p : ℕ) : ℝ :=
  if p ∈ hiPrimes Q0 U then (if 0 ≤ deltaQ w ν x H0 p then 1 else -1) else 1

lemma hiSigns_signs (w : ℝ) (ν : ℤ) (x : ℝ) (H0 Q0 U : ℕ) :
    Signs (hiSigns w ν x H0 Q0 U) := by
  intro p _
  unfold hiSigns
  split_ifs <;> simp

/-- If `m ≤ H0` and `q ∈ hiPrimes Q0 U` with `H0 + 1 ≤ Q0`, then `m * q` has no prime factors in
`midPrimes H0 Q0`, and `signFun (hiSigns ...) (m * q) = hiSigns ... q`. -/
lemma hiPrime_mul_eval {H0 Q0 U m q : ℕ} (w : ℝ) (ν : ℤ) (x : ℝ)
    (hHQ : H0 + 1 ≤ Q0) (hm1 : 1 ≤ m) (hmH : m ≤ H0) (hq : q ∈ hiPrimes Q0 U) :
    (∀ p ∈ midPrimes H0 Q0, Even ((m * q).factorization p)) ∧
      signFun (hiSigns w ν x H0 Q0 U) (m * q) = hiSigns w ν x H0 Q0 U q := by
  obtain ⟨hqP, hqgt, _⟩ := mem_hiPrimes.mp hq
  have hm0 : m ≠ 0 := by omega
  have hq0 : q ≠ 0 := hqP.ne_zero
  constructor
  · intro p hp
    obtain ⟨hpP, hpgt, hple⟩ := mem_midPrimes.mp hp
    have hpm : ¬ p ∣ m := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have hpq : ¬ p ∣ q := fun hd => by
      have := (hqP.eq_one_or_self_of_dvd p hd).resolve_left hpP.ne_one
      omega
    have hnot : ¬ p ∣ m * q := fun hd => by
      rcases hpP.dvd_mul.mp hd with h | h
      · exact hpm h
      · exact hpq h
    rw [Nat.factorization_eq_zero_of_not_dvd hnot]
    exact Even.zero
  · rw [signFun_mul _ hm0 hq0, signFun_prime _ hqP]
    have hm1eq : signFun (hiSigns w ν x H0 Q0 U) m = 1 := by
      rw [signFun, Nat.prod_factorization_eq_prod_primeFactors]
      apply Finset.prod_eq_one
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hple : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      have hnot : p ∉ hiPrimes Q0 U := by
        rw [mem_hiPrimes]; omega
      simp [hiSigns, hnot]
    rw [hm1eq, one_mul]

/-- Main averaging bound: produces a completely multiplicative `f : ℕ → {±1}` whose Cramér
difference is at least `∑_{q ∈ hiPrimes Q0 U} |Δ_q| - M_a * √U * exp(2 √H0)`. -/
theorem exists_signMult_ge (w : ℝ) (ν : ℤ) (x : ℝ) (H0 Q0 : ℕ) (M_a : ℝ)
    (hHQ : H0 + 1 ≤ Q0)
    (hU : ((⌊x⌋₊ : ℤ) + ν).toNat < (H0 + 1) * (Q0 + 1))
    (hMa0 : 0 ≤ M_a)
    (hMa : ∀ n ∈ Icc 1 ⌊x⌋₊, |weightCram w n| ≤ M_a) :
    ∃ f : ℕ → ℂ, Sharp.SignMult f ∧
      (∑ q ∈ hiPrimes Q0 ((⌊x⌋₊ : ℤ) + ν).toNat, |deltaQ w ν x H0 q|) -
        M_a * Real.sqrt (((⌊x⌋₊ : ℤ) + ν).toNat : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ)) ≤
      ‖Sharp.cramDiff f w ν x‖ := by
  classical
  let U : ℕ := ((⌊x⌋₊ : ℤ) + ν).toNat
  let P := midPrimes H0 Q0
  let s := hiSigns w ν x H0 Q0 U
  let F : Finset ℕ → ℕ → ℝ := fun S => signFun (fun p => eps S p * s p)
  have hs : Signs s := hiSigns_signs w ν x H0 Q0 U
  have hFsigns : ∀ S, Signs (fun p => eps S p * s p) := by
    intro S p hp
    rcases eps_signs S p hp with h1 | h1 <;> rcases hs p hp with h2 | h2 <;> simp [h1, h2]
  -- Evaluate the average of `weighted (weightCram w) (F S) ν x` over `S ∈ P.powerset`.
  have hpow : (0 : ℝ) < (2 : ℝ) ^ P.card := by positivity
  have hcardP : ((P.powerset.card : ℕ) : ℝ) = (2 : ℝ) ^ P.card := by
    rw [Finset.card_powerset]; push_cast; rfl
  let val : Finset ℕ → ℝ := fun S => weighted (weightCram w) (F S) ν x
  have hmean :
      (∑ S ∈ P.powerset, val S) / (P.powerset.card : ℝ) =
        ∑ N ∈ Icc 1 U,
          aN w ν x N * (if ∀ p ∈ P, Even (N.factorization p) then signFun s N else 0) := by
    rw [hcardP]
    have hsum : (∑ S ∈ P.powerset, val S) =
        (2 : ℝ) ^ P.card * ∑ N ∈ Icc 1 U,
          aN w ν x N * (if ∀ p ∈ P, Even (N.factorization p) then signFun s N else 0) := by
      calc
        (∑ S ∈ P.powerset, val S)
            = ∑ S ∈ P.powerset, ∑ N ∈ Icc 1 U, aN w ν x N * F S N := by
          refine Finset.sum_congr rfl (fun S _ => weighted_eq_sum_aN w (F S) ν x)
        _ = ∑ N ∈ Icc 1 U, ∑ S ∈ P.powerset, aN w ν x N * F S N := Finset.sum_comm
        _ = ∑ N ∈ Icc 1 U, aN w ν x N * ∑ S ∈ P.powerset, F S N := by
          refine Finset.sum_congr rfl (fun N _ => (Finset.mul_sum _ _ _).symm)
        _ = ∑ N ∈ Icc 1 U, aN w ν x N *
              ((if ∀ p ∈ P, Even (N.factorization p) then (2 : ℝ) ^ P.card else 0) * signFun s N) := by
          refine Finset.sum_congr rfl (fun N _ => ?_)
          congr 1
          exact sum_signFun P s N
        _ = (2 : ℝ) ^ P.card * ∑ N ∈ Icc 1 U,
              aN w ν x N * (if ∀ p ∈ P, Even (N.factorization p) then signFun s N else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun N _ => ?_)
          split_ifs <;> ring
    rw [hsum, mul_div_cancel_left₀ _ hpow.ne']
  -- Split `Icc 1 U` into `hasHi` (divisible by some `q ∈ hiPrimes Q0 U`) and `noHi`.
  let hasHi : Finset ℕ := (Icc 1 U).filter (fun N => ∃ q ∈ hiPrimes Q0 U, q ∣ N)
  let noHi : Finset ℕ := (Icc 1 U).filter (fun N => ¬ ∃ q ∈ hiPrimes Q0 U, q ∣ N)
  have hsplit :
      (∑ N ∈ Icc 1 U,
        aN w ν x N * (if ∀ p ∈ P, Even (N.factorization p) then signFun s N else 0)) =
      (∑ N ∈ hasHi,
        aN w ν x N * (if ∀ p ∈ P, Even (N.factorization p) then signFun s N else 0)) +
      (∑ N ∈ noHi,
        aN w ν x N * (if ∀ p ∈ P, Even (N.factorization p) then signFun s N else 0)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- 1. Evaluate the `hasHi` sum = `∑ q ∈ hiPrimes Q0 U, |deltaQ w ν x H0 q|`.
  have hmain :
      (∑ N ∈ hasHi,
        aN w ν x N * (if ∀ p ∈ P, Even (N.factorization p) then signFun s N else 0)) =
      ∑ q ∈ hiPrimes Q0 U, |deltaQ w ν x H0 q| := by
    -- Biject `(q, m)` with `q ∈ hiPrimes Q0 U`, `m ∈ Icc 1 H0`, `m * q ≤ U` onto `hasHi`.
    let pairs : Finset (ℕ × ℕ) :=
      ((hiPrimes Q0 U) ×ˢ (Icc 1 H0)).filter (fun p => p.2 * p.1 ≤ U)
    have hbij :
        (∑ N ∈ hasHi,
          aN w ν x N * (if ∀ p ∈ P, Even (N.factorization p) then signFun s N else 0)) =
        ∑ p ∈ pairs, aN w ν x (p.2 * p.1) * s p.1 := by
      symm
      refine Finset.sum_bij (fun p _ => p.2 * p.1) ?_ ?_ ?_ ?_
      · intro ⟨q, m⟩ hp
        obtain ⟨hprod, hle⟩ := mem_filter.mp hp
        obtain ⟨hq, hm⟩ := mem_product.mp hprod
        obtain ⟨hqP, _, _⟩ := mem_hiPrimes.mp hq
        obtain ⟨hm1, _⟩ := mem_Icc.mp hm
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm1 hqP.pos, hle⟩, q, hq, dvd_mul_left q m⟩
      · intro ⟨q1, m1⟩ hp1 ⟨q2, m2⟩ hp2 heq
        obtain ⟨hprod1, hle1⟩ := mem_filter.mp hp1
        obtain ⟨hq1, hm1⟩ := mem_product.mp hprod1
        obtain ⟨hprod2, _⟩ := mem_filter.mp hp2
        obtain ⟨hq2, _⟩ := mem_product.mp hprod2
        have hN1 : 1 ≤ m1 * q1 := Nat.mul_pos (mem_Icc.mp hm1).1 (mem_hiPrimes.mp hq1).1.pos
        have hqeq : q1 = q2 := unique_hiPrime_factor hHQ hU hN1 hle1 hq1 hq2
          (dvd_mul_left q1 m1) (heq ▸ dvd_mul_left q2 m2)
        subst hqeq
        have hmeq : m1 = m2 := Nat.eq_of_mul_eq_mul_right (mem_hiPrimes.mp hq1).1.pos heq
        exact Prod.ext rfl hmeq
      · intro N hN
        obtain ⟨hNI, q, hq, hdvd⟩ := mem_filter.mp hN
        obtain ⟨hN1, hNU⟩ := mem_Icc.mp hNI
        obtain ⟨m, hm⟩ := hdvd
        obtain ⟨hqP, hqgt, _⟩ := mem_hiPrimes.mp hq
        have hm1 : 1 ≤ m := by
          by_contra h0; push Not at h0
          have : m = 0 := by omega
          subst this; simp at hm; omega
        have hmH : m ≤ H0 := by
          have : m * (Q0 + 1) ≤ m * q := Nat.mul_le_mul_left m (by omega)
          have hmq : m * q = N := by rw [Nat.mul_comm]; exact hm.symm
          have : m * (Q0 + 1) < (H0 + 1) * (Q0 + 1) := by omega
          have : m < H0 + 1 := Nat.lt_of_mul_lt_mul_right this
          omega
        refine ⟨(q, m), mem_filter.mpr ⟨mem_product.mpr ⟨hq, mem_Icc.mpr ⟨hm1, hmH⟩⟩, ?_⟩, ?_⟩
        · rw [Nat.mul_comm, ← hm]; exact hNU
        · rw [Nat.mul_comm]; exact hm.symm
      · intro ⟨q, m⟩ hp
        obtain ⟨hprod, _⟩ := mem_filter.mp hp
        obtain ⟨hq, hm⟩ := mem_product.mp hprod
        obtain ⟨hm1, hmH⟩ := mem_Icc.mp hm
        have hev := hiPrime_mul_eval w ν x hHQ hm1 hmH hq
        rw [ite_eq_left hev.1, hev.2]
    rw [hbij]
    -- Extend `pairs` to all of `(hiPrimes Q0 U) ×ˢ (Icc 1 H0)` since `aN(m * q) = 0` when `m * q > U`.
    have hext : (∑ p ∈ pairs, aN w ν x (p.2 * p.1) * s p.1) =
        ∑ p ∈ (hiPrimes Q0 U) ×ˢ (Icc 1 H0), aN w ν x (p.2 * p.1) * s p.1 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun ⟨q, m⟩ _ hnot => ?_)
      have hgt : U < m * q := by
        by_contra hle
        exact hnot (mem_filter.mpr ⟨‹_›, not_lt.mp hle⟩)
      have h0 : aN w ν x (m * q) = 0 := by
        unfold aN
        rw [ite_eq_right]
        intro ⟨_, hle⟩
        dsimp [U] at hgt
        omega
      simp [h0]
    rw [hext, Finset.sum_product]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    dsimp only
    rw [← Finset.sum_mul]
    change deltaQ w ν x H0 q * hiSigns w ν x H0 Q0 U q = |deltaQ w ν x H0 q|
    simp only [hiSigns, ite_eq_left hq]
    split_ifs with h0
    · rw [mul_one, abs_of_nonneg h0]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
  -- 2. Bound the `noHi` sum in absolute value by `M_a * (badSet H0 Q0 U).card`.
  have hnoHi_bound :
      -(M_a * Real.sqrt (U : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ))) ≤
        ∑ N ∈ noHi,
          aN w ν x N * (if ∀ p ∈ P, Even (N.factorization p) then signFun s N else 0) := by
    have hfilter :
        (∑ N ∈ noHi,
          aN w ν x N * (if ∀ p ∈ P, Even (N.factorization p) then signFun s N else 0)) =
        ∑ N ∈ badSet H0 Q0 U, aN w ν x N * signFun s N := by
      rw [show badSet H0 Q0 U = noHi.filter (fun N => ∀ p ∈ P, Even (N.factorization p)) by
        ext N
        simp only [badSet, noHi, mem_filter, P]
        push Not
        tauto]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun N _ => ?_)
      split_ifs <;> ring
    rw [hfilter]
    have habs :
        |∑ N ∈ badSet H0 Q0 U, aN w ν x N * signFun s N| ≤
          M_a * ((badSet H0 Q0 U).card : ℝ) := by
      calc
        |∑ N ∈ badSet H0 Q0 U, aN w ν x N * signFun s N|
            ≤ ∑ N ∈ badSet H0 Q0 U, |aN w ν x N * signFun s N| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _N ∈ badSet H0 Q0 U, M_a := by
          refine Finset.sum_le_sum (fun N _ => ?_)
          rw [abs_mul]
          have hs1 : |signFun s N| = 1 := by
            rcases signFun_sign s hs N with h | h <;> simp [h]
          rw [hs1, mul_one]
          unfold aN
          split_ifs with hc
          · exact hMa _ (mem_Icc.mpr ⟨by omega, by omega⟩)
          · simp [hMa0]
        _ = M_a * ((badSet H0 Q0 U).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hbad := badSet_card_le H0 Q0 U
    have htot : |∑ N ∈ badSet H0 Q0 U, aN w ν x N * signFun s N| ≤
        M_a * Real.sqrt (U : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ)) := by
      calc
        _ ≤ M_a * ((badSet H0 Q0 U).card : ℝ) := habs
        _ ≤ M_a * (Real.sqrt (U : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ))) :=
          mul_le_mul_of_nonneg_left hbad hMa0
        _ = M_a * Real.sqrt (U : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ)) := by ring
    linarith [(abs_le.mp htot).1]
  -- 3. Pick a sign pattern `S ∈ P.powerset` achieving at least the mean.
  obtain ⟨S, _, hS⟩ := exists_ge_mean P.powerset (Finset.powerset_nonempty P) val
  refine ⟨fun n => (F S n : ℂ), signFun_SignMult _ (hFsigns S), ?_⟩
  have hre : (Sharp.cramDiff (fun n => (F S n : ℂ)) w ν x).re = val S := by
    rw [cramDiff_cast (F S) w ν x]
    simp [val]
  have hle : (∑ q ∈ hiPrimes Q0 U, |deltaQ w ν x H0 q|) -
      M_a * Real.sqrt (U : ℝ) * Real.exp (2 * Real.sqrt (H0 : ℝ)) ≤ val S := by
    rw [hmean, hsplit, hmain] at hS
    linarith
  exact hle.trans (hre ▸ Complex.re_le_norm _)

end SharpLogAvg
