import Mathlib
import SelbergPackStmt

noncomputable section
open scoped BigOperators ArithmeticFunction.omega
open SelbergPack
namespace SieveProbe1018
/-- A purely finite first-moment truncation inequality. The inputs are masses
 w, nonnegative costs ell, total mass G, and their exact first moment G*A. -/
theorem finite_first_moment {ι : Type*} (T : Finset ι)
    (w ell : ι → ℝ) (G A H : ℝ) (hH : 0 < H)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hell : ∀ i ∈ T, 0 ≤ ell i)
    (hG : ∑ i ∈ T, w i = G)
    (hM : ∑ i ∈ T, w i * ell i = G * A) :
    G * (1 - A / H) ≤ ∑ i ∈ T, if ell i ≤ H then w i else 0 := by
  have hpoint : ∀ i ∈ T,
      w i * (1 - ell i / H) ≤ if ell i ≤ H then w i else 0 := by
    intro i hi
    split_ifs with h
    · have : 0 ≤ w i * (ell i / H) :=
        mul_nonneg (hw i hi) (div_nonneg (hell i hi) hH.le)
      nlinarith
    · have hlt : H < ell i := lt_of_not_ge h
      have : 1 < ell i / H := (one_lt_div hH).mpr hlt
      exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) (by linarith)
  calc
    _ = ∑ i ∈ T, w i * (1 - ell i / H) := by
      simp_rw [mul_sub, mul_one, ← mul_div_assoc]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hG, hM]
    _ ≤ _ := Finset.sum_le_sum hpoint

/-- Exact log-moment identity for independent finite prime subsets. -/
theorem subset_moment {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w nu ell : ι → ℝ) (hnu : ∀ i ∈ S, (1 + w i) * nu i = w i) :
    (∑ T ∈ S.powerset, (∏ i ∈ T, w i) * ∑ i ∈ T, ell i) =
      (∏ i ∈ S, (1 + w i)) * ∑ i ∈ S, nu i * ell i := by
  revert hnu
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro hnu
    have hsub : ∀ i ∈ S, (1 + w i) * nu i = w i :=
      fun i hi => hnu i (Finset.mem_insert_of_mem hi)
    have haν := hnu a (Finset.mem_insert_self a S)
    have hmoment := ih hsub
    rw [Finset.sum_powerset_insert ha]
    have hinsert :
        (∑ T ∈ S.powerset, (∏ i ∈ insert a T, w i) * ∑ i ∈ insert a T, ell i) =
          w a * ell a * (∏ i ∈ S, (1 + w i)) +
            w a * ((∏ i ∈ S, (1 + w i)) * ∑ i ∈ S, nu i * ell i) := by
      calc
        _ = ∑ T ∈ S.powerset,
            (w a * ell a * (∏ i ∈ T, w i) +
              w a * ((∏ i ∈ T, w i) * ∑ i ∈ T, ell i)) := by
          apply Finset.sum_congr rfl
          intro T hT
          have haT : a ∉ T := fun hh => ha (Finset.mem_powerset.mp hT hh)
          rw [Finset.prod_insert haT, Finset.sum_insert haT]
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.prod_one_add, hmoment]
    rw [hmoment, hinsert, Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      _ = (1 + w a) * (∏ i ∈ S, (1 + w i)) *
          (nu a * ell a + ∑ i ∈ S, nu i * ell i) := by
        rw [mul_add]
        conv_rhs => enter [1]; rw [mul_assoc, mul_left_comm _ (nu a), ← mul_assoc, haν]
        ring
      _ = _ := rfl


theorem terms_apply (s : SelbergPack.SelbergSieve) (d : ℕ) :
    s.selbergTerms d = s.nu d * ∏ p ∈ d.primeFactors, (1 / (1 - s.nu p)) := by
  by_cases hd : d = 0
  · subst d; simp
  · simp [SelbergPack.Sieve.selbergTerms, ArithmeticFunction.prodPrimeFactors_apply, hd]

theorem terms_mult (s : SelbergPack.SelbergSieve) : s.selbergTerms.IsMultiplicative := by
  exact s.nu_mult.pmul (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _)

theorem terms_pos (s : SelbergPack.SelbergSieve) (d : ℕ) (hd : d ∣ s.prodPrimes) :
    0 < s.selbergTerms d := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_squarefree.ne_zero hd
  have hsq : Squarefree d := s.prodPrimes_squarefree.squarefree_of_dvd hd
  rw [← Nat.prod_primeFactors_of_squarefree hsq, (terms_mult s).map_prod_of_prime]
  · apply Finset.prod_pos
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd
    rw [terms_apply, hpp.primeFactors, Finset.prod_singleton]
    exact mul_pos (s.nu_pos_of_prime p hpp hpd) (one_div_pos.mpr (sub_pos.mpr (s.nu_lt_one_of_prime p hpp hpd)))
  · exact fun p hp => Nat.prime_of_mem_primeFactors hp

theorem sum_divisors_subsets (P : ℕ) (hP : Squarefree P) (F : ℕ → ℝ) :
    (∑ d ∈ P.divisors, F d) =
      ∑ T ∈ P.primeFactors.powerset, F (∏ p ∈ T, p) := by
  rw [← Nat.divisors_filter_squarefree_of_squarefree hP,
    Nat.sum_divisors_filter_squarefree hP.ne_zero, Nat.factors_eq]
  simp only [List.toFinset_coe, Nat.primeFactors]
  apply Finset.sum_congr rfl
  intro T hT
  rw [T.prod_val, Function.id_def]

theorem g_prime (s : SelbergPack.SelbergSieve) (p : ℕ) (hp : p.Prime) :
    s.selbergTerms p = s.nu p / (1 - s.nu p) := by
  rw [terms_apply s, hp.primeFactors]
  simp only [Finset.prod_singleton]
  ring

theorem one_add_g (s : SelbergPack.SelbergSieve) (p : ℕ) (hp : p.Prime) (hd : p ∣ s.prodPrimes) :
    1 + s.selbergTerms p = (1 - s.nu p)⁻¹ := by
  rw [g_prime s p hp]
  have hne : 1 - s.nu p ≠ 0 := ne_of_gt (sub_pos.mpr (s.nu_lt_one_of_prime p hp hd))
  field_simp
  ring

theorem log_nat_prod (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    Real.log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  intro p h
  exact_mod_cast (hp p h).ne_zero

theorem full_mass (s : SelbergPack.SelbergSieve) :
    (∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d) =
      ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹ := by
  rw [sum_divisors_subsets s.prodPrimes s.prodPrimes_squarefree]
  calc
    _ = ∑ T ∈ s.prodPrimes.primeFactors.powerset, ∏ p ∈ T, s.selbergTerms p := by
      apply Finset.sum_congr rfl
      intro T hT
      exact (terms_mult s).map_prod_of_prime T
        (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp))
    _ = ∏ p ∈ s.prodPrimes.primeFactors, (1 + s.selbergTerms p) :=
      (Finset.prod_one_add _).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      exact one_add_g s p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

theorem full_log_moment (s : SelbergPack.SelbergSieve) :
    (∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d * Real.log (d : ℝ)) =
      (∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d) *
        ∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log (p : ℝ) := by
  rw [sum_divisors_subsets s.prodPrimes s.prodPrimes_squarefree
    (fun d => s.selbergTerms d * Real.log (d : ℝ))]
  calc
    _ = ∑ T ∈ s.prodPrimes.primeFactors.powerset,
        (∏ p ∈ T, s.selbergTerms p) * ∑ p ∈ T, Real.log (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro T hT
      have hprime : ∀ p ∈ T, p.Prime :=
        fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
      rw [(terms_mult s).map_prod_of_prime T hprime, log_nat_prod T hprime]
    _ = (∏ p ∈ s.prodPrimes.primeFactors, (1 + s.selbergTerms p)) *
        ∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log (p : ℝ) := by
      apply subset_moment
      intro p hp
      rw [one_add_g s p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
        g_prime s p (Nat.prime_of_mem_primeFactors hp)]
      ring
    _ = _ := by
      rw [full_mass]
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      exact one_add_g s p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- The pack denominator has a relative error bounded by the first log moment.
 In particular no Rankin exponent or exponential-tail machinery is required. -/
theorem bounding_sum_first_moment (s : SelbergPack.SelbergSieve) (hD : 1 < s.level) :
    ((∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) *
      (1 - 2 * (∑ p ∈ s.prodPrimes.primeFactors,
        s.nu p * Real.log (p : ℝ)) / Real.log s.level)) ≤
      s.selbergBoundingSum := by
  have hlog : 0 < Real.log s.level := Real.log_pos hD
  have h := finite_first_moment s.prodPrimes.divisors
    (fun d => s.selbergTerms d) (fun d => Real.log (d : ℝ))
    (∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d)
    (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log (p : ℝ))
    (Real.log s.level / 2) (by positivity)
    (fun d hd => (terms_pos s d (Nat.dvd_of_mem_divisors hd)).le)
    (fun d hd => Real.log_natCast_nonneg d) rfl (full_log_moment s)
  rw [full_mass] at h
  have hs : (∑ d ∈ s.prodPrimes.divisors,
      if Real.log (d : ℝ) ≤ Real.log s.level / 2 then s.selbergTerms d else 0) =
      s.selbergBoundingSum := by
    unfold SelbergPack.SelbergSieve.selbergBoundingSum
    apply Finset.sum_congr rfl
    intro d hd
    have hdpos : 0 < (d : ℝ) := by
      exact_mod_cast Nat.pos_of_mem_divisors hd
    have hcond : Real.log (d : ℝ) ≤ Real.log s.level / 2 ↔
        ((d ^ 2 : ℕ) : ℝ) ≤ s.level := by
      rw [Nat.cast_pow]
      constructor
      · intro hh
        apply (Real.log_le_log_iff (by positivity) (by linarith : 0 < s.level)).mp
        rw [Real.log_pow]
        norm_num
        linarith
      · intro hh
        have hl := Real.log_le_log (by positivity : 0 < (d : ℝ) ^ 2) hh
        rw [Real.log_pow] at hl
        norm_num at hl
        linarith
    exact if_congr hcond rfl rfl
  rw [hs] at h
  convert h using 1 <;> ring

theorem bounding_sum_half (s : SelbergPack.SelbergSieve) (hD : 1 < s.level)
    (hlevel : 4 * (∑ p ∈ s.prodPrimes.primeFactors,
      s.nu p * Real.log (p : ℝ)) ≤ Real.log s.level) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) / 2 ≤
      s.selbergBoundingSum := by
  have hG : 0 ≤ ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹ := by
    apply Finset.prod_nonneg
    intro p hp
    apply inv_nonneg.mpr
    exact (sub_pos.mpr (s.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))).le
  have hlog : 0 < Real.log s.level := Real.log_pos hD
  have hfactor : (1 : ℝ) / 2 ≤ 1 -
      2 * (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log (p : ℝ)) /
        Real.log s.level := by
    have hdiv : 2 * (∑ p ∈ s.prodPrimes.primeFactors,
        s.nu p * Real.log (p : ℝ)) / Real.log s.level ≤ (1 : ℝ) / 2 :=
      (div_le_iff₀ hlog).mpr (by linarith)
    linarith
  calc
    _ = (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) * ((1 : ℝ) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor hG
    _ ≤ _ := bounding_sum_first_moment s hD


/-- Apply n47 to an auxiliary unit-mass sieve concentrated at zero. Its
remainder is exactly one for every divisor, including divisors outside P. -/
theorem sum_three_pow (h47 : SelbergPack.RemSumLeOfConst)
    (s : SelbergPack.SelbergSieve) :
    (∑ d ∈ s.prodPrimes.divisors, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d else 0) ≤
      s.level * (1 + Real.log s.level) ^ 3 := by
  let t : SelbergPack.SelbergSieve :=
    { s with
      support := {0}
      weights := fun _ => 1
      weights_nonneg := fun _ => zero_le_one
      totalMass := 0 }
  have ht : ∀ d : ℕ, t.rem d = 1 := by
    intro d
    simp [SelbergPack.Sieve.rem, SelbergPack.Sieve.multSum, t, Finset.filter_singleton]
  have h := h47 t 1 (by intro d hd; rw [ht]; norm_num)
  simpa only [ht, abs_one, mul_one, one_mul] using h

theorem upper_one (h38 : SelbergPack.FundamentalTheoremSimple)
    (h47 : SelbergPack.RemSumLeOfConst) (s : SelbergPack.SelbergSieve)
    (hD : 1 < s.level) (hX : 0 ≤ s.totalMass)
    (hlevel : 4 * (∑ p ∈ s.prodPrimes.primeFactors,
      s.nu p * Real.log (p : ℝ)) ≤ Real.log s.level)
    (hrem : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ 1) :
    s.siftedSum ≤ 2 * s.totalMass *
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) +
      s.level * (1 + Real.log s.level) ^ 3 := by
  have hG : 0 < ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹ := by
    apply Finset.prod_pos
    intro p hp
    exact inv_pos.mpr (sub_pos.mpr (s.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      2 * s.totalMass * (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) := by
    calc
      _ ≤ s.totalMass / ((∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) / 2) :=
        div_le_div_of_nonneg_left hX (by positivity) (bounding_sum_half s hD hlevel)
      _ = _ := by rw [Finset.prod_inv_distrib]; field_simp <;> ring
  refine (h38 s).trans (add_le_add hmain ?_)
  refine le_trans (Finset.sum_le_sum fun d hd => ?_) (sum_three_pow h47 s)
  split_ifs
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hrem d hd) (by positivity : 0 ≤ (3 : ℝ) ^ ω d)
  · exact le_rfl

end SieveProbe1018
