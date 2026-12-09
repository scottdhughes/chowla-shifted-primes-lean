import MobPlan

/-! Local, unfrozen draft. No gate submission.
Indices start at zero: `width ... 0` is the paper's w_1.
Helper definitions copied into a fresh namespace; the exact target is MobPlan.BandProduct.
-/

noncomputable section
open scoped BigOperators

namespace BandPort1030

def primes (c w : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))

def width (c κ L : ℝ) (i : ℕ) : ℝ := L ^ κ * (8 * c) ^ i

def t (c κ θ L : ℝ) : ℝ := (θ - κ) * Real.log L / Real.log (8 * c)

def rho (c : ℝ) : ℝ := Real.log c / Real.log (8 * c)

def count (c κ θ L : ℝ) : ℕ := ⌊1 + t c κ θ L - rho c⌋₊

def retained (c κ θ L : ℝ) (T : Finset ℕ) : Finset ℕ :=
  Finset.range (count c κ θ L) \ T

def bandUnion (c κ L : ℝ) (I : Finset ℕ) : Finset ℕ :=
  I.biUnion (fun i => primes c (width c κ L i))

def euler (r : ℝ) (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - r / (p : ℝ))

def gamma (c κ θ : ℝ) : ℝ := (θ - κ) * Real.log c / Real.log (8 * c)

/-- Membership and normalizations pin the lower-open, upper-closed band. -/
def SemanticPins : Prop :=
  (∀ c w : ℝ, ∀ p : ℕ, p ∈ primes c w ↔
    p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w)) ∧
  (∀ c w : ℝ, (∑ p ∈ primes c w, (1 : ℝ) / p) = Band.Vsum c w) ∧
  primes 2 (Real.log 7 / 2) = {3, 5, 7} ∧
  primes 2 (Real.log 5) = {7, 11, 13, 17, 19, 23} ∧
  (∀ c κ L : ℝ, width c κ L 0 = L ^ κ) ∧
  (∀ c κ L : ℝ, ∀ i : ℕ, width c κ L (i + 1) = 8 * c * width c κ L i) ∧
  euler 1 {3, 5, 7} = (16 : ℝ) / 35 ∧
  euler 2 {3, 5, 7} = (1 : ℝ) / 7

/-- Includes zero bands. K=0 is deliberately excluded from the threshold equivalence. -/
def CountStatement : Prop :=
  ∀ c κ θ L : ℝ, 1 < c → 0 < κ → κ < θ → 1 ≤ L →
    (∀ i : ℕ, i < count c κ θ L ↔ c * width c κ L i ≤ L ^ θ) ∧
    t c κ θ L - rho c < (count c κ θ L : ℝ) ∧
    (count c κ θ L : ℝ) ≤ t c κ θ L + 1 - rho c ∧
    (∀ K : ℕ, 1 ≤ K → (K ≤ count c κ θ L ↔
      Real.exp ((Real.log c + ((K : ℝ) - 1) * Real.log (8 * c)) / (θ - κ)) ≤ L))

/-- The upper comparison has exactly zero error. -/
def OneBandStatement : Prop :=
  ∀ c w r : ℝ, 0 ≤ r → r ≤ Real.exp w →
    0 ≤ euler r (primes c w) ∧
    euler r (primes c w) ≤ Real.exp (-r * Band.Vsum c w)

/-- A union over geometrically separated bands is the product over those bands. -/
def FactorizationStatement : Prop :=
  ∀ c κ L : ℝ, 1 < c → 0 < κ → 1 ≤ L → ∀ I : Finset ℕ, ∀ r : ℝ,
    euler r (bandUnion c κ L I) =
      ∏ i ∈ I, euler r (primes c (width c κ L i))

/-- Uniform in the omitted set and both sieve dimensions. A positive decay base is explicit. -/
def UniformStatement : Prop :=
  ∀ c κ θ eps : ℝ, ∀ K : ℕ, 1 < c → 0 < κ → κ < θ →
    0 < eps → eps < Real.log c →
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L →
      K ≤ count c κ θ L ∧
      ∀ T : Finset ℕ, T ⊆ Finset.range (count c κ θ L) → T.card < K →
      ∀ r : ℕ, (r = 1 ∨ r = 2) →
        euler (r : ℝ) (bandUnion c κ L (retained c κ θ L T)) ≤
          (Real.exp eps / c) ^ (r * (count c κ θ L - T.card)) ∧
        euler (r : ℝ) (bandUnion c κ L (retained c κ θ L T)) ≤
          (Real.exp eps / c) ^ (r * (count c κ θ L - K))

/-- Absorbs the explicit constant into any positive power loss; same L0 works for r=1,2. -/
def PowerStatement : Prop :=
  ∀ c κ θ loss : ℝ, ∀ K : ℕ, 1 < c → 0 < κ → κ < θ → 0 < loss →
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L →
      K ≤ count c κ θ L ∧
      ∀ T : Finset ℕ, T ⊆ Finset.range (count c κ θ L) → T.card < K →
      ∀ r : ℕ, (r = 1 ∨ r = 2) →
        euler (r : ℝ) (bandUnion c κ L (retained c κ θ L T)) ≤
          L ^ (-(r : ℝ) * gamma c κ θ + loss)

/-- Optional two-sided log comparison: the union counts each prime once, so no N_* loss. -/
def LogErrorStatement : Prop :=
  ∀ c κ L : ℝ, 1 < c → 0 < κ → 1 ≤ L → Real.log 4 ≤ L ^ κ →
    ∀ I : Finset ℕ, ∀ r : ℕ, (r = 1 ∨ r = 2) →
    let P := bandUnion c κ L I
    0 < euler (r : ℝ) P ∧
    -2 * (r : ℝ) ^ 2 * Real.exp (-(L ^ κ)) ≤
      Real.log (euler (r : ℝ) P) + (r : ℝ) * ∑ i ∈ I, Band.Vsum c (width c κ L i) ∧
    Real.log (euler (r : ℝ) P) + (r : ℝ) * ∑ i ∈ I, Band.Vsum c (width c κ L i) ≤ 0

/-- Candidate intermediate; depends only on the target's existing VThree hypothesis. -/
def BandProduct : Prop := SemanticPins ∧ CountStatement ∧ OneBandStatement ∧
  FactorizationStatement ∧ (Mob.VThree → UniformStatement ∧ PowerStatement)

end BandPort1030
