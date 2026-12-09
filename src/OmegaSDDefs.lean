import Mathlib

/-!
# Frozen definitions for OmegaSD (the paper, Corollary cor:additive, second part: the main term
of (eq:omegacompare), lines 490-498, with Lemma lem:coeff, lines 452-469)

Imports Mathlib only. Only definitions; no proofs. `Ω = ArithmeticFunction.cardFactors`.

* `dzPP z j`, `dz z n` : the generalized divisor function `d_z(n)` of [Montgomery–Vaughan, (7.56)],
 `ζ(s)^z = ∑ d_z(n) n^{-s}`: multiplicative with `d_z(p^j) = z (z+1) ⋯ (z+j-1) / j!`. `dz z 0 = 0`.
* `MV717` : a NAMED INPUT: [Montgomery–Vaughan, Multiplicative number theory I, Theorem 7.17]: "Let
 `D_z(x) = ∑_{n ≤ x} d_z(n)`, and let `R` be any positive real number. If `x ≥ 2`, then
 `D_z(x) = x (log x)^{z-1} / Γ(z) + O(x (log x)^{Re z - 2})` uniformly for `|z| ≤ R`."
 `1/Γ(z)` is `(Complex.Gamma z)⁻¹`, which is `0` at `z = 0, -1, -2, …` (Mathlib: `Gamma (-n) = 0`), as it
 must be.
* `hw w N` : `h_w(N) = ∏_{p ∣ N, 2 < p ≤ w} (p-1)/(p-2)` (line 490; multiplicative, `h_w(q^j) = (q-1)/(q-2)`
 for odd `q ≤ w`, `1` for the other primes). Each prime of `N` enters once.
* `PiW w` : `Π(w) = 2 ∏_{2 < p ≤ w} (1 - 1/(p-1)^2)`: on odd integers `v_w = Π(w) h_w` (line 490).
* `gfac α q` : the factor of `𝔊` at an odd prime `q` (line 168): `(1 - α/q)^{-1} (1 - 1/q)^α (1 - (1-α)/(q-1)^2)`.
* `Gw w α` : `2^{1-α} ∏_{2 < q ≤ w} gfac α q`, the product `𝔊(α)` of line 168 cut at `w`. (The full product
 differs from it by a factor `1 + O(1/w)`, uniformly for `0 ≤ α ≤ R < 3`; the infinite product is not used
 in this file.)
* `SDBody` : the main term of (eq:omegacompare), line 498, uniformly in `w ≥ 3` and `2 ≤ k ≤ R log log X`
 (the range of Lemma lem:coeff), `R < 3`: with `y = log log X`, `α = (k-1)/y`,
 `Π(w) ∑_{N ≤ X, N odd, Ω(N) = k} h_w(N) = (X / log X) (y^{k-1}/(k-1)!) (Gw(w, α)/Γ(1+α) + O(k/y² + 1/w))`.
* `Main := MV717 → SDBody` : the target.
* Pins: `DzPin` (`d_1 = 1`, `d_0 = δ`, `d_2 = τ`, `d_{-1} = μ`, the values at `p`, `p²`, `p³`, multiplicativity),
 `HwPin`, `GwPin`, `SumPin` (a sum up to a height `X = 25` that is itself a term).
-/

namespace OmegaSD

open Finset

/-- `d_z(p^j) = z (z+1) ⋯ (z+j-1) / j!`. -/
noncomputable def dzPP (z : ℂ) (j : ℕ) : ℂ := (ascPochhammer ℂ j).eval z / (j.factorial : ℂ)

/-- The generalized divisor function `d_z(n)`; `dz z 0 = 0`. -/
noncomputable def dz (z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, dzPP z (n.factorization p)

/-- NAMED INPUT: [Montgomery–Vaughan, Theorem 7.17]. -/
def MV717 : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → ∀ x : ℝ, 2 ≤ x →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, dz z n -
        (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹‖ ≤
      C * x * Real.log x ^ (z.re - 2)

/-- `h_w(N) = ∏_{p ∣ N, 2 < p ≤ w} (p-1)/(p-2)`. -/
noncomputable def hw (w : ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ w), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- `Π(w) = 2 ∏_{2 < p ≤ w} (1 - 1/(p-1)^2)`. -/
noncomputable def PiW (w : ℝ) : ℝ :=
  2 * ∏ p ∈ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ 2 < p), (1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- The factor of `𝔊(α)` at the odd prime `q`. -/
noncomputable def gfac (α : ℝ) (q : ℕ) : ℝ :=
  (1 - α / (q : ℝ))⁻¹ * (1 - 1 / (q : ℝ)) ^ α * (1 - (1 - α) / ((q : ℝ) - 1) ^ 2)

/-- `𝔊(α)` cut at `w`: `2^{1-α} ∏_{2 < q ≤ w} gfac α q`. -/
noncomputable def Gw (w α : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - α) * ∏ q ∈ (Icc 1 ⌊w⌋₊).filter (fun q : ℕ => q.Prime ∧ 2 < q), gfac α q

/-- The main term of (eq:omegacompare), uniformly in `w ≥ 3` and `2 ≤ k ≤ R log log X`, `R < 3`. -/
def SDBody : Prop :=
  ∀ R : ℝ, 0 < R → R < 3 → ∃ C X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ w : ℝ, 3 ≤ w → ∀ k : ℕ, 2 ≤ k →
    (k : ℝ) ≤ R * Real.log (Real.log X) →
    |PiW w * ∑ N ∈ (Icc 1 ⌊X⌋₊).filter
          (fun N : ℕ => Odd N ∧ ArithmeticFunction.cardFactors N = k), hw w N -
        X / Real.log X * (Real.log (Real.log X) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (Gw w (((k : ℝ) - 1) / Real.log (Real.log X)) /
            Real.Gamma (1 + ((k : ℝ) - 1) / Real.log (Real.log X)))| ≤
      C * (X / Real.log X) * (Real.log (Real.log X) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        ((k : ℝ) / Real.log (Real.log X) ^ 2 + 1 / w)

/-- TARGET: the main term from [Montgomery–Vaughan, Theorem 7.17]. -/
def Main : Prop := MV717 → SDBody

/-- PIN: `d_1 = 1`, `d_0 = δ`, `d_2 = τ`, `d_{-1} = μ` on `n ≥ 1`; `d_z(p) = z`, `d_z(p²) = z(z+1)/2`,
`d_z(p³) = z(z+1)(z+2)/6`; `d_z` is multiplicative. -/
def DzPin : Prop :=
  (∀ n : ℕ, 1 ≤ n → dz 1 n = 1) ∧
  (∀ n : ℕ, 1 ≤ n → dz 0 n = if n = 1 then 1 else 0) ∧
  (∀ n : ℕ, 1 ≤ n → dz 2 n = (n.divisors.card : ℂ)) ∧
  (∀ n : ℕ, 1 ≤ n → dz (-1) n = ((ArithmeticFunction.moebius n : ℤ) : ℂ)) ∧
  (∀ (z : ℂ) (p : ℕ), p.Prime →
    dz z p = z ∧ dz z (p ^ 2) = z * (z + 1) / 2 ∧ dz z (p ^ 3) = z * (z + 1) * (z + 2) / 6) ∧
  ∀ (z : ℂ) (m n : ℕ), Nat.Coprime m n → dz z (m * n) = dz z m * dz z n

/-- PIN: values of `h_w` and `Π(w)`. -/
def HwPin : Prop :=
  hw 5 15 = 8 / 3 ∧ hw 3 15 = 2 ∧ hw 5 9 = 2 ∧ hw 5 21 = 2 ∧ hw 5 25 = 4 / 3 ∧ hw 100 8 = 1 ∧
  hw (9 / 2) 15 = 2 ∧ PiW 2 = 2 ∧ PiW 3 = 3 / 2 ∧ PiW 5 = 45 / 32 ∧ PiW (9 / 2) = 3 / 2

/-- PIN: values of `Gw`: `Gw(w, 1) = 1`, `Gw(w, 0) = Π(w)`, `Gw(5, 2) = 17/18`, `Gw(3, 2) = 5/6`. -/
def GwPin : Prop :=
  (∀ w : ℝ, Gw w 1 = 1) ∧ (∀ w : ℝ, Gw w 0 = PiW w) ∧ Gw 5 2 = 17 / 18 ∧ Gw 3 2 = 5 / 6

/-- PIN: the sum of `SDBody` at `X = 25`, `w = 5`, `k = 2`: the odd `N ≤ 25` with `Ω(N) = 2` are
`9, 15, 21, 25`, and `2 + 8/3 + 2 + 4/3 = 8`. The height `25` is itself a term. -/
def SumPin : Prop :=
  ∑ N ∈ (Icc 1 ⌊(25 : ℝ)⌋₊).filter
      (fun N : ℕ => Odd N ∧ ArithmeticFunction.cardFactors N = 2), hw 5 N = 8

end OmegaSD
