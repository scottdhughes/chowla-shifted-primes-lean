import Mathlib

/-!
# Frozen definitions for DkRes (the paper: the definition of `A_{k,h}` and `Q_{k,h}`, lines 106-110;
Corollary cor:titchmarsh, lines 112-117; Lemma lem:dkmodel and its proof, lines 354-371)

Imports Mathlib only. Only definitions; no proofs. This file holds the analytic half of Corollary
cor:titchmarsh: the residue polynomial `Q_{k,h}` and the two analytic facts that the proof of Lemma lem:dkmodel
uses. The lemma itself and the corollary are stated in a later file, which imports this one and `WeightedDefs`.

* `dk k` : `d_k` with complex values, `d_k = 1 * ⋯ * 1` (`k` factors); `dk k n` is the cast of `TypeI.tau k n` of
 the file `TypeIDefs` of the earlier stages (the same expression).
* `zeta1 s` : `(s − 1) ζ(s)`, with its value `1` at `s = 1` (Mathlib's `riemannZeta 1` is a junk value).
* `locFactor k h q s` : the factor at the prime `q` of `A_{k,h}(s)` (line 108): `q/(q−1) · (1 − q^{−s})^k` if
 `q ∣ h`, and `q/(q−1) · (1 − (1 − q^{−s})^k/(q − 1))` if not.
* `A k h s = ∏_q locFactor k h q s` over all primes (line 108; absolutely convergent for `Re s > 0`), and
 `Aw k h w s`, the same product over the primes `q ≤ w` (`A^{(w)}`, line 367).
* `resCoeff k U m` : the `m`-th Taylor coefficient at `s = 1` of `((s−1)ζ(s))^k U(s)/s`.
* `ResPoly k U T = ∑_{j<k} T^j/j! · resCoeff k U (k−1−j)`: for `U` analytic at `1`,
 `x · ResPoly k U (log x) = Res_{s=1} x^s ζ(s)^k U(s)/s` (expand `x^s = x ∑_j (log x)^j (s−1)^j/j!`).
* `Q k h T = ResPoly k (A k h) T` : the polynomial `Q_{k,h}` of line 110, of degree `k − 1`, with complex values
 (`RealPin` says they are real).

Pins (they test that the definitions are what the paper means):
* `MultPin` : the product converges absolutely for `Re s > 0`, `h ≠ 0` (so `A` is not a junk value).
* `AnalyticPin` : `zeta1` is analytic everywhere, and `A k h` is analytic at every `s` with `Re s > 0`.
* `PositivePin` : `A_{k,h}(1)` is real and positive for `k ≥ 1`.
* `OnePin` : `Q_{1,h} = 1` (for `k = 1` the corollary is a weak form of the prime number theorem, line 119).
* `LeadPin` : the leading coefficient of `Q_{k,h}` is `A_{k,h}(1)/(k−1)!` (line 119).
* `TitchConst` : for `k = 2`, `A_{2,h}(1) = ζ(2)ζ(3)/ζ(6) · ∏_{q ∣ h} (q−1)²/(q²−q+1)` (Titchmarsh's constant,
 line 119).
* `RealPin` : `Q_{k,h}(T)` is real.
* `ResiduePin` : `x Q_{k,h}(log x)` is the residue, written as `(2πi)^{-1} ∮_{|s−1|=1/2} x^s ζ(s)^k A_{k,h}(s)/s ds`.
* `SumPin` : `DkTwistBody` at `u = 1_{m=1}` is `∑_{m ≤ X} d_k(m) = X P_k(log X) + O_k(X^{1−1/(2k)})`,
 `X P_k(log X) = Res_{s=1} X^s ζ(s)^k/s` (line 367).

Targets:
* `DkTwistBody` (line 367): for `u` with `∑_m |u(m)| m^{−1/2} ≤ M`,
 `∑_{N ≤ X} (d_k * u)(N) = Res_{s=1} X^s ζ(s)^k U(s)/s + O_k(M X^{1−1/(2k)})`, `U(s) = ∑_m u(m) m^{−s}`, for
 every `X ≥ 1`. The constant depends on `k` only. The convolution is written over the divisors of `N ≥ 1`, so
 no value at `0` is read (`u 0` is free: `0^{−1/2} = 0` in Lean, and `LSeries` omits the term at `0`).
* `TailBody` (line 367, last two sentences): for `w ≥ 2`, `|h| < w`, the polynomials of `A^{(w)}` and `A_{k,h}`
 differ by at most `K (log w)^{k−1}/w · (1 + |T|)^{k−1}`, `K` depending on `k` and `h`. (All primes of `h` are
 below `w`, so `A^{(w)}/A_{k,h}` is the product over `q > w` of the inverses of the factors at `q ∤ h`.)
-/

namespace Titch

open Finset

/-- `d_k` with complex values. -/
noncomputable def dk (k n : ℕ) : ℂ := (((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) n : ℕ) : ℂ)

/-- `(s − 1) ζ(s)`, with its value `1` at `s = 1`. -/
noncomputable def zeta1 (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

/-- The factor at the prime `q` of `A_{k,h}(s)` (line 108). -/
noncomputable def locFactor (k : ℕ) (h : ℤ) (q : ℕ) (s : ℂ) : ℂ :=
  if (q : ℤ) ∣ h then (q : ℂ) / ((q : ℂ) - 1) * (1 - (q : ℂ) ^ (-s)) ^ k
  else (q : ℂ) / ((q : ℂ) - 1) * (1 - (1 - (q : ℂ) ^ (-s)) ^ k / ((q : ℂ) - 1))

/-- `A_{k,h}(s)` (line 108): the product of the factors over all primes. -/
noncomputable def A (k : ℕ) (h : ℤ) (s : ℂ) : ℂ := ∏' q : Nat.Primes, locFactor k h (q : ℕ) s

/-- `A^{(w)}(s)` (line 367): the product of the factors over the primes `q ≤ w`. -/
noncomputable def Aw (k : ℕ) (h : ℤ) (w : ℝ) (s : ℂ) : ℂ :=
  ∏ q ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, locFactor k h q s

/-- The `m`-th Taylor coefficient at `s = 1` of `((s−1)ζ(s))^k U(s)/s`. -/
noncomputable def resCoeff (k : ℕ) (U : ℂ → ℂ) (m : ℕ) : ℂ :=
  iteratedDeriv m (fun s : ℂ => zeta1 s ^ k * U s / s) 1 / (m.factorial : ℂ)

/-- `x · ResPoly k U (log x) = Res_{s=1} x^s ζ(s)^k U(s)/s` for `U` analytic at `1`. -/
noncomputable def ResPoly (k : ℕ) (U : ℂ → ℂ) (T : ℝ) : ℂ :=
  ∑ j ∈ range k, (T : ℂ) ^ j / (j.factorial : ℂ) * resCoeff k U (k - 1 - j)

/-- The polynomial `Q_{k,h}` (line 110): `x Q_{k,h}(log x) = Res_{s=1} x^s ζ(s)^k A_{k,h}(s)/s`. -/
noncomputable def Q (k : ℕ) (h : ℤ) (T : ℝ) : ℂ := ResPoly k (A k h) T

/-- Pin: the product defining `A_{k,h}` converges absolutely for `Re s > 0` (line 109). -/
def MultPin : Prop :=
  ∀ (k : ℕ) (h : ℤ) (s : ℂ), h ≠ 0 → 0 < s.re →
    Summable (fun q : Nat.Primes => ‖locFactor k h (q : ℕ) s - 1‖) ∧
      Multipliable (fun q : Nat.Primes => locFactor k h (q : ℕ) s)

/-- Pin: `(s−1)ζ(s)` is entire and `A_{k,h}` is analytic in `Re s > 0`. -/
def AnalyticPin : Prop :=
  (∀ s : ℂ, AnalyticAt ℂ zeta1 s) ∧
    ∀ (k : ℕ) (h : ℤ), h ≠ 0 → ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ (A k h) s

/-- Pin: `A_{k,h}(1)`, the singular series, is real and positive for `k ≥ 1`. -/
def PositivePin : Prop :=
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → (A k h 1).im = 0 ∧ 0 < (A k h 1).re

/-- Pin: `Q_{1,h} = 1`. -/
def OnePin : Prop := ∀ (h : ℤ) (T : ℝ), h ≠ 0 → Q 1 h T = 1

/-- Pin: the coefficient of `T^{k−1}` in `Q_{k,h}` is `A_{k,h}(1)/(k−1)!`. -/
def LeadPin : Prop :=
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → resCoeff k (A k h) 0 = A k h 1

/-- Pin: Titchmarsh's constant, `A_{2,h}(1) = ζ(2)ζ(3)/ζ(6) · ∏_{q ∣ h} (q−1)²/(q²−q+1)` (line 119). -/
def TitchConst : Prop :=
  ∀ h : ℤ, h ≠ 0 →
    A 2 h 1 = riemannZeta 2 * riemannZeta 3 / riemannZeta 6 *
      ∏ q ∈ h.natAbs.primeFactors, (((q : ℂ) - 1) ^ 2 / ((q : ℂ) ^ 2 - (q : ℂ) + 1))

/-- Pin: `Q_{k,h}(T)` is real. -/
def RealPin : Prop := ∀ (k : ℕ) (h : ℤ) (T : ℝ), 1 ≤ k → h ≠ 0 → (Q k h T).im = 0

/-- Pin: `x Q_{k,h}(log x)` is the residue at `s = 1` of `x^s ζ(s)^k A_{k,h}(s)/s`, as a contour integral. -/
def ResiduePin : Prop :=
  ∀ (k : ℕ) (h : ℤ) (x : ℝ), 1 ≤ k → h ≠ 0 → 0 < x →
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ s in C((1 : ℂ), 1 / 2), (x : ℂ) ^ s * riemannZeta s ^ k * A k h s / s) =
      (x : ℂ) * Q k h (Real.log x)

/-- Target (line 367): `∑_{N ≤ X} (d_k * u)(N) = Res_{s=1} X^s ζ(s)^k U(s)/s + O_k(M X^{1−1/(2k)})` for `X ≥ 1`,
where `U(s) = ∑_m u(m) m^{−s}` and `∑_m |u(m)| m^{−1/2} ≤ M`. -/
def DkTwistBody : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K : ℝ, ∀ (u : ℕ → ℂ) (M X : ℝ), 1 ≤ X →
    Summable (fun m : ℕ => ‖u m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ))) →
    ∑' m : ℕ, ‖u m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M →
    ‖∑ N ∈ Icc 1 ⌊X⌋₊, (∑ d ∈ N.divisors, dk k d * u (N / d)) -
        (X : ℂ) * ResPoly k (LSeries u) (Real.log X)‖ ≤
      K * M * X ^ (1 - 1 / (2 * (k : ℝ)))

/-- `∑_{m ≤ X} d_k(m) = X P_k(log X) + O_k(X^{1−1/(2k)})` for `X ≥ 1`, `X P_k(log X) = Res_{s=1} X^s ζ(s)^k/s`
(line 367). -/
def DkSumBody : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K : ℝ, ∀ X : ℝ, 1 ≤ X →
    ‖∑ N ∈ Icc 1 ⌊X⌋₊, dk k N - (X : ℂ) * ResPoly k (fun _ => 1) (Real.log X)‖ ≤
      K * X ^ (1 - 1 / (2 * (k : ℝ)))

/-- Pin: `DkTwistBody` at `u = 1_{m = 1}`. -/
def SumPin : Prop := DkTwistBody → DkSumBody

/-- Target (line 367, last two sentences): the polynomials of `A^{(w)}` and of `A_{k,h}` differ by at most
`K (log w)^{k−1}/w · (1 + |T|)^{k−1}` for `w ≥ 2`, `|h| < w`. -/
def TailBody : Prop :=
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ K : ℝ, ∀ w T : ℝ, 2 ≤ w → ((|h| : ℤ) : ℝ) < w →
    ‖ResPoly k (Aw k h w) T - ResPoly k (A k h) T‖ ≤
      K * Real.log w ^ (k - 1) / w * (1 + |T|) ^ (k - 1)

/-- Target of DkRes: the twisted divisor sum. -/
def MainTwist : Prop := DkTwistBody

/-- Target of DkRes: the tail of the Euler product. -/
def MainTail : Prop := TailBody

end Titch
