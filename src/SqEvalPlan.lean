import SqEvalDefs

/-!
Definitions and statements only for SqEval.
Hand sources: n31 (steps 3--5), n36 (steps 1, 2, 6--8); neither is a graph dependency.
The one coefficient U below is a finite atom sum. Its finite-product formula is
an internal lemma of the constant proof, not a second definition of U.

Separate statements: (1) Bridge and (4) Weights. Step (2) stays inside the
constant/weighted proofs, using OwnerSqModelPins.vwFactor and a uniform bound
on vw nu w 1. ConvSum is the permitted summatory form of (3).
All exponents of log are real. All cutoffs are real, with natural floors.
No new module-system commands, axioms, or proofs occur in this file.
-/

namespace SqEvalPlan

open Finset

def ep (p : ℕ) : ℕ := if p % 4 = 3 then 2 else 1

def oddP (ν : ℤ) : Finset ℕ := ν.natAbs.primeFactors.filter (fun p : ℕ => p ≠ 2)

noncomputable def PP (ν : ℤ) (w : ℝ) : Finset ℕ :=
  (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs)

noncomputable def Qset (ν : ℤ) (w : ℝ) : Finset ℕ := oddP ν ∪ PP ν w

noncomputable def cw (ν : ℤ) (p : ℕ) : ℝ :=
  if p ∣ ν.natAbs then -1 else 1 / ((p : ℝ) - 2)

/-- Only a = 0, 1 is used: even nu gives (1,-1), odd nu gives (0,1). -/
def eps2 (ν : ℤ) (a : ℕ) : ℝ :=
  if ν % 2 = 0 then (if a = 0 then 1 else -1) else (if a = 0 then 0 else 1)

def atomM (a : ℕ) (S : Finset ℕ) : ℕ := 2 ^ a * ∏ p ∈ S, p ^ ep p

noncomputable def atomW (ν : ℤ) (a : ℕ) (S : Finset ℕ) : ℝ :=
  eps2 ν a * ∏ p ∈ S, cw ν p

/-- Verbatim finite product from SqModel.VwFactor. -/
noncomputable def hw (ν : ℤ) (w : ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs),
    (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- Integer subtraction and integer gcd; negative nu is retained. -/
noncomputable def g (ν : ℤ) (w : ℝ) (N : ℕ) : ℝ :=
  Sq.b N * hw ν w N * (if Int.gcd ((N : ℤ) - ν) (2 * ν) = 1 then 1 else 0)

/-- Exactly the sum in SqEval.LandauShanks. -/
noncomputable def BB (Y : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊Y⌋₊, Sq.b n

noncomputable def GG (ν : ℤ) (w X : ℝ) : ℝ := ∑ N ∈ Icc 1 ⌊X⌋₊, g ν w N

/-- U = sum of coefficient/m over all finite atoms; common to (5) and (6). -/
noncomputable def UU (ν : ℤ) (w : ℝ) : ℝ :=
  ∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset, atomW ν a S / (atomM a S : ℝ)

/-- Values included in ConvSum to pin the newly introduced objects. -/
def AtomPins : Prop :=
  ep 3 = 2 ∧ ep 5 = 1 ∧ eps2 (-2) 1 = -1 ∧ eps2 (-3) 1 = 1 ∧
  Qset 3 5 = {3, 5} ∧ Qset 2 2 = ∅ ∧
  atomM 1 {3, 5} = 90 ∧ atomW 3 1 {3, 5} = -1 / 3 ∧
  BB 2 = 2 ∧ BB 5 = 4 ∧
  hw 3 5 15 = 4 / 3 ∧ g 3 5 10 = 4 / 3 ∧ g 3 5 9 = 0 ∧
  g 2 5 5 = 4 / 3 ∧ g 2 5 10 = 0 ∧
  GG 1 3 10 = 4 ∧ GG 2 3 10 = 4 ∧
  UU 1 3 = 5 / 9 ∧ UU 3 5 = 64 / 135

/-- (3): exact reduction, all real w and X, with nu nonzero. -/
def ConvSum : Prop :=
  (∀ ν : ℤ, ν ≠ 0 → ∀ w X : ℝ,
    GG ν w X = ∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
      atomW ν a S * BB (X / (atomM a S : ℝ))) ∧ AtomPins

/-- (4): two bounds uniform in w; this statement also includes nu = 0. -/
def Weights : Prop :=
  ∀ (ν : ℤ) (w : ℝ),
    (∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
        |atomW ν a S| / Real.sqrt (atomM a S : ℝ)) ≤
      2 ^ (1 + (oddP ν).card) * Real.exp 2 ∧
    (∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
        |atomW ν a S| * (1 + Real.log (atomM a S : ℝ)) / (atomM a S : ℝ)) ≤
      2 ^ (2 + (oddP ν).card) * Real.exp 2

/-- (5): C is chosen after the Landau constant C0 and nu, before EVERY w and X.
The extra assertion C >= 0 costs nothing. No bound on w is assumed. -/
def Evaluation : Prop :=
  ∀ C0 : ℝ, (∀ Y : ℝ, 2 ≤ Y →
    |BB Y - SqEval.KL * Y * Real.log Y ^ (-(1 / 2 : ℝ))| ≤
      C0 * Y * Real.log Y ^ (-(3 / 2 : ℝ))) →
    ∀ ν : ℤ, ν ≠ 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ w X : ℝ, 4 ≤ X →
      |GG ν w X - SqEval.KL * UU ν w * X * Real.log X ^ (-(1 / 2 : ℝ))| ≤
        C * X * Real.log X ^ (-(3 / 2 : ℝ))

/-- Exact cutoff condition for the finite constant identity. -/
def Covers (ν : ℤ) (w : ℝ) : Prop :=
  ∀ p ∈ (2 * ν.natAbs).primeFactors, (p : ℝ) ≤ w

noncomputable def finiteConstant (ν : ℤ) (w : ℝ) : ℝ :=
  (∏ q ∈ ν.natAbs.primeFactors.filter (fun q : ℕ => q % 4 = 3), (1 + 1 / (q : ℝ))) *
    ∏ q ∈ range (⌊w⌋₊ + 1), SqEval.aFac ν q

/-- (6): exact identity once all primes of 2|nu| are covered; the tail estimate
also needs w >= 3. The coefficient 2 improves the route's 4, by n36.
The pins at (3,2) and (7,3) expose the missing-prime boundary. -/
def Constant : Prop :=
  (∀ (ν : ℤ) (w : ℝ), ν ≠ 0 → Covers ν w →
    SqModel.vw ν w 1 * UU ν w = finiteConstant ν w) ∧
  (∀ (ν : ℤ) (w : ℝ), ν ≠ 0 → 3 ≤ w → Covers ν w →
    0 ≤ SqEval.KL * SqModel.vw ν w 1 * UU ν w - SqEval.Cnu ν ∧
    SqEval.KL * SqModel.vw ν w 1 * UU ν w - SqEval.Cnu ν ≤ 2 * SqEval.Cnu ν / w) ∧
  UU 3 2 = 4 / 9 ∧ UU 7 3 = 80 / 147 ∧
  finiteConstant 3 2 = 4 / 3 ∧ finiteConstant 7 3 = 20 / 21 ∧
  Covers 2 2 ∧ ¬ Covers 3 2 ∧ ¬ Covers 7 3

/-- Real form of Mob.atInt SqModel.bC at p+nu; zero is deliberately omitted. -/
noncomputable def bAt (ν : ℤ) (p : ℕ) : ℝ :=
  if 0 < (p : ℤ) + ν then Sq.b ((p : ℤ) + ν).toNat else 0

noncomputable def primeSum (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, a p

noncomputable def theta (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) * a p

/-- (1): exact count correction, real/complex bridge, and boundary pins.
No restriction on nu or x is needed. -/
def Bridge : Prop :=
  (∀ (ν : ℤ) (x : ℝ),
    (SqEval.count ν x : ℝ) = primeSum (bAt ν) x +
      (if ν < 0 ∧ ν.natAbs.Prime ∧ ν.natAbs ≤ ⌊x⌋₊ then 1 else 0)) ∧
  (∀ (ν : ℤ) (p : ℕ),
    Mob.atInt SqModel.bC ((p : ℤ) + ν) = ((bAt ν p : ℝ) : ℂ)) ∧
  bAt 1 2 = 0 ∧ bAt 1 3 = 1 ∧ bAt (-2) 2 = 0 ∧ bAt (-2) 3 = 1 ∧ bAt (-5) 3 = 0 ∧
  primeSum (bAt (-2)) 3 = 1 ∧ theta (bAt (-2)) 3 = Real.log 3

/-- The real weighted conclusion, with exactly the eta range of SqStep. -/
def WeightedAsym : Prop :=
  ∀ (η : ℝ) (ν : ℤ), 0 < η → η < 1 / 2 → ν ≠ 0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      |theta (bAt ν) x - SqEval.Cnu ν * x * Real.log x ^ (-(1 / 2 : ℝ))| ≤
        K * x * Real.log x ^ (-(3 / 4 : ℝ) + η)

/-- (7): only the two hypotheses already present in MainSqEval. -/
def WeightedStep : Prop := SqEval.SqStep → SqEval.LandauShanks → WeightedAsym

/-- (8): abstract nonnegative sequence ON THE PRIMES, with no upper bound.
c is arbitrary real; K' and x1 may depend on a,c,eta,K,x0. -/
def PartialSum : Prop :=
  ∀ (a : ℕ → ℝ) (c η K x0 : ℝ),
    (∀ p : ℕ, p.Prime → 0 ≤ a p) → 0 < η → η < 1 / 2 →
    (∀ x : ℝ, x0 ≤ x →
      |theta a x - c * x * Real.log x ^ (-(1 / 2 : ℝ))| ≤
        K * x * Real.log x ^ (-(3 / 4 : ℝ) + η)) →
    ∃ K' x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      |primeSum a x - c * x * Real.log x ^ (-(3 / 2 : ℝ))| ≤
        K' * x * Real.log x ^ (-(7 / 4 : ℝ) + η)

/-- Root proof interface. For the target n48, submit a theorem
 root_of (hb : Bridge) (hw : WeightedStep) (hp : PartialSum) : SqEval.MainSqEval
with --uses in that order. The proof chooses eta' = eta if eta < 1/2, else 1/4,
applies PartialSum to bAt nu (nonnegative), then absorbs the Bridge correction.
Evaluation is proved using ConvSum and Weights; WeightedStep uses Evaluation
and Constant. These are future --uses edges, never hand-derivation edges. -/
def RootAssembly : Prop := Bridge → WeightedStep → PartialSum → SqEval.MainSqEval

end SqEvalPlan
