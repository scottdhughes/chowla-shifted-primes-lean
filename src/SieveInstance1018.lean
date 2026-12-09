import Mathlib
import SelbergPackStmt

noncomputable section
open scoped BigOperators ArithmeticFunction.omega
open ArithmeticFunction

open SelbergPack
namespace SieveProbe1018

def localDensity (r : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.prodPrimeFactors (fun _ => (r : ℝ))).pdiv .id

theorem localDensity_mult (r : ℕ) : (localDensity r).IsMultiplicative := by
  unfold localDensity
  exact (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _).pdiv ArithmeticFunction.isMultiplicative_id.natCast

theorem localDensity_prime (r p : ℕ) (hp : p.Prime) :
    localDensity r p = (r : ℝ) / (p : ℝ) := by
  simp [localDensity, ArithmeticFunction.prodPrimeFactors_apply, hp.ne_zero, hp.primeFactors]

/-- Push a finite collection of inputs through Q, keeping all multiplicities.
 This handles signed affine forms by taking natAbs before this construction. -/
def fiberSieve (A : Finset ℕ) (Q : ℕ → ℕ) (P r : ℕ)
    (hP : Squarefree P) (hr : 0 < r)
    (hp : ∀ p : ℕ, p.Prime → p ∣ P → r < p)
    (D : ℝ) (hD : 1 ≤ D) : SelbergPack.SelbergSieve where
  support := A.image Q
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun m => ((A.filter (fun n => Q n = m)).card : ℝ)
  weights_nonneg := fun _ => Nat.cast_nonneg _
  totalMass := A.card
  nu := localDensity r
  nu_mult := localDensity_mult r
  nu_pos_of_prime := by
    intro p hprime hdiv
    rw [localDensity_prime r p hprime]
    exact div_pos (by exact_mod_cast hr) (by exact_mod_cast hprime.pos)
  nu_lt_one_of_prime := by
    intro p hprime hdiv
    rw [localDensity_prime r p hprime]
    exact (div_lt_one (by exact_mod_cast hprime.pos)).mpr (by exact_mod_cast hp p hprime hdiv)
  level := D
  one_le_level := hD

theorem fiber_sum (A : Finset ℕ) (Q : ℕ → ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ A.image Q, ((A.filter (fun n => Q n = m)).card : ℝ) * f m) =
      ∑ n ∈ A, f (Q n) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_fiberwise_of_maps_to'
      (fun n hn => Finset.mem_image_of_mem Q hn) f)

theorem fiber_multSum (A : Finset ℕ) (Q : ℕ → ℕ) (P r : ℕ)
    (hP : Squarefree P) (hr : 0 < r)
    (hp : ∀ p : ℕ, p.Prime → p ∣ P → r < p)
    (D : ℝ) (hD : 1 ≤ D) (d : ℕ) :
    (fiberSieve A Q P r hP hr hp D hD).multSum d =
      ((A.filter (fun n => d ∣ Q n)).card : ℝ) := by
  simp only [SelbergPack.Sieve.multSum, fiberSieve]
  calc
    _ = ∑ m ∈ A.image Q,
        ((A.filter (fun n => Q n = m)).card : ℝ) * (if d ∣ m then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [mul_ite, mul_one, mul_zero]
    _ = _ := by
      rw [fiber_sum]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem fiber_siftedSum (A : Finset ℕ) (Q : ℕ → ℕ) (P r : ℕ)
    (hP : Squarefree P) (hr : 0 < r)
    (hp : ∀ p : ℕ, p.Prime → p ∣ P → r < p)
    (D : ℝ) (hD : 1 ≤ D) :
    (fiberSieve A Q P r hP hr hp D hD).siftedSum =
      ((A.filter (fun n => Nat.Coprime P (Q n))).card : ℝ) := by
  simp only [SelbergPack.Sieve.siftedSum, fiberSieve]
  calc
    _ = ∑ m ∈ A.image Q,
        ((A.filter (fun n => Q n = m)).card : ℝ) * (if Nat.Coprime P m then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [mul_ite, mul_one, mul_zero]
      rfl
    _ = _ := by
      rw [fiber_sum]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

end SieveProbe1018
