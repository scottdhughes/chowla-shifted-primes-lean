import Mathlib

open scoped BigOperators

namespace Amp

def PrimeBands {N : ℕ} (bands : Fin N → Finset ℕ) : Prop :=
  ∀ i : Fin N, ∀ p ∈ bands i, Nat.Prime p

def DisjointBands {N : ℕ} (bands : Fin N → Finset ℕ) : Prop :=
  ∀ i j : Fin N, i ≠ j → Disjoint (bands i) (bands j)

def omega {N : ℕ} (bands : Fin N → Finset ℕ) (i : Fin N) (n : ℕ) : ℕ :=
  ((bands i).filter (fun p => p ∣ n)).card

def varpi {N : ℕ} (bands : Fin N → Finset ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => 1 ≤ omega bands i n)).card

def before {N : ℕ} (T : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j ∉ T ∧ j.val < T.sup (fun i => i.val))

def F {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) (n : ℕ) : ℚ :=
  (∏ i ∈ T, if 1 ≤ omega bands i n then (1 : ℚ) else 0) *
    ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0

def A {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) : Finset ℕ :=
  (T.pi bands).image (fun f => ∏ i ∈ T.attach, f i.val i.property)

def rho {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) (h : ℕ) : ℚ :=
  (∏ i ∈ T, (1 + (omega bands i h : ℚ))⁻¹) *
    ∏ j ∈ before T, if omega bands j h = 0 then (1 : ℚ) else 0

def selectedDivisors {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) : Finset ℕ :=
  (A bands T).filter (fun a => a ∣ n)

def divisorSum {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) : ℚ :=
  ∑ a ∈ selectedDivisors bands T n, rho bands T (n / a)

def absDivisorSum {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) : ℚ :=
  ∑ a ∈ selectedDivisors bands T n, |rho bands T (n / a)|

def NoSelectedSquare {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) : Prop :=
  ∀ i ∈ T, ∀ p ∈ bands i, ¬ p ^ 2 ∣ n

def tiny : Fin 4 → Finset ℕ := ![{2, 3}, {5}, {7, 11}, ∅]

def DefsPins : Prop :=
  PrimeBands tiny ∧ DisjointBands tiny ∧
  omega tiny 0 12 = 2 ∧ omega tiny 0 4 = 1 ∧ omega tiny 2 0 = 2 ∧
  varpi tiny 30 = 2 ∧
  before ({0, 2} : Finset (Fin 4)) = {1} ∧
  F tiny {0, 2} 14 = 1 ∧ F tiny {0, 2} 70 = 0 ∧ F tiny {0, 3} 2 = 0 ∧
  rho tiny {0, 2} 6 = (1 / 3 : ℚ) ∧ rho tiny {0, 2} 30 = 0 ∧
  A tiny {0, 2} = {14, 21, 22, 33} ∧ A tiny {0, 3} = ∅ ∧
  selectedDivisors tiny {0, 2} 154 = {14, 22} ∧
  divisorSum tiny {0, 2} 154 = 1 ∧ absDivisorSum tiny {0, 2} 154 = 1 ∧
  F tiny {0} 0 = 1 ∧ rho tiny {0} 0 = (1 / 3 : ℚ) ∧
  divisorSum tiny {0} 0 = (2 / 3 : ℚ) ∧
  ¬ NoSelectedSquare tiny {0} 4 ∧ NoSelectedSquare tiny {0} 50

end Amp
