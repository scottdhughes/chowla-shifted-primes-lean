import AmpDefs

open scoped BigOperators

namespace Amp

def PartI : Prop :=
  ∀ (N : ℕ) (bands : Fin N → Finset ℕ),
    PrimeBands bands → DisjointBands bands →
    ∀ K : ℕ, 1 ≤ K → ∀ n : ℕ,
      (if K ≤ varpi bands n then (1 : ℚ) else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard K, F bands T n

def PartII : Prop :=
  ∀ (N : ℕ) (bands : Fin N → Finset ℕ),
    PrimeBands bands → DisjointBands bands →
    ∀ K : ℕ, 1 ≤ K → ∀ T : Finset (Fin N), T.card = K →
      ∀ n : ℕ, NoSelectedSquare bands T n →
        F bands T n = divisorSum bands T n

def PartIII : Prop :=
  ∀ (N : ℕ) (bands : Fin N → Finset ℕ),
    PrimeBands bands → DisjointBands bands →
    ∀ K : ℕ, 1 ≤ K → ∀ T : Finset (Fin N), T.card = K →
      ∀ n : ℕ, absDivisorSum bands T n ≤ (1 : ℚ)

end Amp
