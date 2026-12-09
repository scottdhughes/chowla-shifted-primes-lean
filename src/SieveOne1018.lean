import MobPlan
import SieveAnalytic1018
import SieveInstance1018
import Residue1018

noncomputable section
open scoped BigOperators ArithmeticFunction.omega
namespace SieveProbe1018

theorem squarefree_prime_product (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  revert hs
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    intro hs
    have hpp := hs p (Finset.mem_insert_self p S)
    have hsub : ∀ q ∈ S, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpp (hsub q hq)).mpr (fun he => hp (he ▸ hq))
    rw [Finset.prod_insert hp, Nat.squarefree_mul hcop]
    exact ⟨hpp.squarefree, ih hsub⟩

theorem one_density (d : ℕ) (hd : d ≠ 0) : localDensity 1 d = 1 / (d : ℝ) := by
  simp [localDensity, ArithmeticFunction.prodPrimeFactors_apply, hd]

theorem log_moment_pos (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (hne : S.Nonempty) : 0 < ∑ p ∈ S, Real.log p / p := by
  apply Finset.sum_pos
  · intro p hp
    exact div_pos (Real.log_pos (by exact_mod_cast (hs p hp).one_lt))
      (by exact_mod_cast (hs p hp).pos)
  · exact hne

theorem sieve_one (h38 : SelbergPack.FundamentalTheoremSimple)
    (h47 : SelbergPack.RemSumLeOfConst) : MobPlan.SieveOne := by
  intro S a b Y1 Y2 D hprime hD hlevel
  have hs : ∀ p ∈ S, p.Prime := fun p hp => (hprime p hp).1
  by_cases he : S = ∅
  · subst S
    simp
    have herr : 0 ≤ D * (1 + Real.log D) ^ 3 := by
      have := Real.log_nonneg hD
      positivity
    have hlen : (0 : ℝ) ≤ (Y2 - Y1 : ℕ) := Nat.cast_nonneg _
    linarith
  have hDD : 1 < D := by
    have hm := log_moment_pos S hs (Finset.nonempty_iff_ne_empty.mpr he)
    have hl : 0 < Real.log D := by linarith
    exact (Real.log_pos_iff (by linarith : 0 ≤ D)).mp hl
  let P := ∏ p ∈ S, p
  have hP : Squarefree P := squarefree_prime_product S hs
  have hfac : P.primeFactors = S := Nat.primeFactors_prod hs
  have haP : Nat.Coprime a P := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((hs p hp).coprime_iff_not_dvd.mpr (hprime p hp).2).symm
  have hlocal : ∀ p : ℕ, p.Prime → p ∣ P → 1 < p := fun p hp _ => hp.one_lt
  let Q : ℕ → ℕ := fun n => ((a : ℤ) * n + b).natAbs
  let s := fiberSieve (Finset.Ioc Y1 Y2) Q P 1 hP (by omega) hlocal D hD
  have hmass : s.totalMass = ((Y2 - Y1 : ℕ) : ℝ) := by simp [s, fiberSieve]
  have hmom : (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log (p : ℝ)) =
      ∑ p ∈ S, Real.log p / p := by
    change (∑ p ∈ P.primeFactors, localDensity 1 p * Real.log (p : ℝ)) = _
    rw [hfac]
    apply Finset.sum_congr rfl
    intro p hp
    rw [one_density p (hs p hp).ne_zero]
    ring
  have hrem : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ 1 := by
    intro d hd
    have hdpos := Nat.pos_of_mem_divisors hd
    have had : Nat.Coprime a d := haP.of_dvd_right (Nat.dvd_of_mem_divisors hd)
    change |s.multSum d - localDensity 1 d * s.totalMass| ≤ 1
    rw [fiber_multSum, hmass, one_density d (Nat.ne_of_gt hdpos)]
    simpa only [Q, ← Int.natCast_dvd, div_eq_mul_inv, one_mul, mul_one, mul_comm] using
      affine_error Y1 Y2 d a b hdpos had
  have hb := upper_one h38 h47 s hDD (by rw [hmass]; positivity)
    (by rw [hmom]; exact hlevel) hrem
  rw [fiber_siftedSum, hmass] at hb
  have hprod : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) =
      ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    change (∏ p ∈ P.primeFactors, (1 - localDensity 1 p)) = _
    rw [hfac]
    apply Finset.prod_congr rfl
    intro p hp
    rw [one_density p (hs p hp).ne_zero]
  rw [hprod] at hb
  have hcount : ((Finset.Ioc Y1 Y2).filter (fun n => Nat.Coprime P (Q n))) =
      (Finset.Ioc Y1 Y2).filter (fun n : ℕ => ∀ p ∈ S, ¬ (p : ℤ) ∣ (a : ℤ) * n + b) := by
    apply Finset.filter_congr
    intro n hn
    simp only [P, Nat.coprime_prod_left_iff]
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    rw [(hs p hp).coprime_iff_not_dvd]
    simp only [Q, Int.natCast_dvd]
  rw [hcount] at hb
  exact hb

end SieveProbe1018
