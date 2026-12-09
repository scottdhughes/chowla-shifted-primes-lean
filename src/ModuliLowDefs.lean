import Mathlib
import FundLemmaDefs
import ModuliDefs
import BVDefs

/-!
# Frozen definitions for ModuliLow (the paper, Corollary cor:modulilow, lines 1172-1174; proof at lines
1178-1200)

Imports Mathlib and the frozen `FundLemmaDefs` (`FundLemma.Lower`), `ModuliDefs` (`Moduli.band`, `Moduli.Lw`,
`Moduli.Sh`, `Moduli.DyadicIn`, `Moduli.BandEst`) and `BVDefs` (`BV.BVIn`). Only definitions; no proofs.

The conclusion.
* `cnt b Cs h` : the number of primes `p ≡ b (mod h)` with `h < p ≤ h (log h)^Cs`.
* `exc b Cs H` : the integers `1 ≤ h ≤ H` coprime to `b` with FEWER than `(log h)^(Cs - 3)` such primes.
* `Body` : for every `A > 0` there is `Cs` (the `C_♯` of the text; it depends on `A` only) such that for every integer
 `b ≠ 0` there are `C, H0` with `#exc b Cs H ≤ C H (log H)^{-A}` for `H ≥ H0`.

The five hypotheses of the target. Each is the text of a statement that is already kernel-checked outside this
stage (the top-level audit composes them at the audit); none is to be proved here.
* `LowIn` : the second estimate of Theorem thm:low (lines 1162-1164) at `ξ = 1`, written without the structure
 `Dirty.Data` of the chain, in the words of `Moduli.CofIn`: the bands are `Moduli.band c (w i)`, `i < K0`, with
 `w i = w1 (8c)^{t_i}`, `t` strictly increasing, `c w_i ≤ L^ϑ`, for EVERY start `C_♭ log L ≤ w1 ≤ L^κ` and every
 `C_♭ ≥ C_♭0`. It is the text of `ThmCof.Low2Body` with `X : Data` replaced by `(K0, w)` and `ξ` by `1`. The order
 of the constants is that of `ThmCof.Low2Body`: `B` after `A`; `K0` and `C_♭0` after `(c, κ, ϑ)`; all BEFORE `ν`.
* `BV.BVIn` : the Bombieri-Vinogradov theorem (maximum over `y ≤ x` and over the classes).
* `FundLemma.Lower` : the lower bound of the fundamental lemma of sieve theory (FundLemma).
* `Moduli.DyadicIn` : at least `c y / log y` primes in `(y, 2y]` for `y ≥ y0`.
* `Moduli.BandEst` : `|∑_{p ∈ band c w} 1/p - log c| ≤ C / w` for `c ≥ 1`, `w ≥ log 2` (Mertens).

Target: `Main := LowIn → BV.BVIn → FundLemma.Lower → Moduli.DyadicIn → Moduli.BandEst → Body`.

Lean edge cases, all deliberate: `Real.log 1 = 0` and `0 ^ y = 0` for real `y ≠ 0`, `0 ^ 0 = 1`; so for `h = 1` the
range of `p` is empty and `h = 1` is in `exc` exactly when `Cs = 3`. This changes `#exc` by at most one.
-/

namespace ModuliLow

open Finset

/-! ## The conclusion -/

/-- The number of primes `p ≡ b (mod h)` with `h < p ≤ h (log h)^Cs`. -/
noncomputable def cnt (b : ℤ) (Cs : ℝ) (h : ℕ) : ℕ :=
  ((Icc 1 ⌊(h : ℝ) * Real.log (h : ℝ) ^ Cs⌋₊).filter fun p : ℕ =>
    p.Prime ∧ (p : ℤ) ≡ b [ZMOD (h : ℤ)] ∧ h < p).card

open Classical in
/-- The exceptional moduli: `1 ≤ h ≤ H`, `(h, b) = 1`, fewer than `(log h)^(Cs - 3)` primes counted by `cnt`. -/
noncomputable def exc (b : ℤ) (Cs H : ℝ) : Finset ℕ :=
  (Icc 1 ⌊H⌋₊).filter fun h : ℕ =>
    Nat.Coprime h b.natAbs ∧ (cnt b Cs h : ℝ) < Real.log (h : ℝ) ^ (Cs - 3)

/-- Corollary cor:modulilow (lines 1172-1174). `Cs` depends on `A` only. -/
def Body : Prop :=
  ∀ A : ℝ, 0 < A → ∃ Cs : ℝ, ∀ b : ℤ, b ≠ 0 → ∃ C H0 : ℝ, ∀ H : ℝ, H0 ≤ H →
    ((exc b Cs H).card : ℝ) ≤ C * H * Real.log H ^ (-A)

/-! ## Hypothesis 1: Theorem thm:low, second estimate, at `ξ = 1` -/

/-- Theorem thm:low, second estimate, every start `C_♭ log L ≤ w1 ≤ L^κ`, at `ξ = 1`. -/
def LowIn : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (w1 : ℝ) (w : Fin K0 → ℝ) (wc : ℝ),
            Cflat * Real.log (Real.log x) ≤ w1 → w1 ≤ Real.log x ^ κ →
            (∃ t : Fin K0 → ℕ, StrictMono t ∧ ∀ i : Fin K0, w i = w1 * (8 * c) ^ (t i)) →
            (∀ i : Fin K0, c * w i ≤ Real.log x ^ θ) →
            Real.log x ^ B ≤ wc → wc ≤ Real.exp (Real.log x ^ (1 - κ)) →
            ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                ‖Moduli.Sh K0 c w
                    (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw wc n : ℝ)) : ℂ)) ν x h‖ ≤
              C * x * Real.log x ^ (-A)

/-! ## Target and pins -/

/-- Corollary cor:modulilow from Theorem thm:low, the Bombieri-Vinogradov theorem and three classical facts. -/
def Main : Prop := LowIn → BV.BVIn → FundLemma.Lower → Moduli.DyadicIn → Moduli.BandEst → Body

/-- Pin on `cnt`. With `(log 2)^Cs = 3/2` the range for `h = 2` is `2 < p ≤ 3`: one prime for `b = 1` (the upper end
is included), none for `b = 2` (the lower end is strict: `p = 2` is not counted). With `(log 4)^Cs = 3` the range for
`h = 4` is `4 < p ≤ 12`: the primes `7, 11` for `b = 3` and for `b = -1`, the prime `5` for `b = 1`. With `Cs = 3`
the range for `h = 4` is `4 < p ≤ 4 (log 4)^3 = 10.65…`, rounded DOWN: only `7` for `b = 3` (not `11`). -/
def CntPin : Prop :=
  cnt 1 (Real.log (3 / 2) / Real.log (Real.log 2)) 2 = 1 ∧
  cnt 2 (Real.log (3 / 2) / Real.log (Real.log 2)) 2 = 0 ∧
  cnt 3 (Real.log 3 / Real.log (Real.log 4)) 4 = 2 ∧
  cnt 1 (Real.log 3 / Real.log (Real.log 4)) 4 = 1 ∧
  cnt (-1) (Real.log 3 / Real.log (Real.log 4)) 4 = 2 ∧
  cnt 3 3 4 = 1

/-- Pin on `exc`. For `Cs = 3` the threshold is `(log h)^0 = 1`: `h = 1, 2` have no prime in the range, `h = 4` has
exactly one (`p = 7`, range `4 < p ≤ 10`) and is NOT exceptional (the count may equal the threshold), and `h = 3` is
left out because it is not coprime to `b = 3`. The end `H` is included. With `(log 4)^Cs = 3`, `b = 1`: one prime
(`5`) and threshold `3/(log 4)^3 > 1`, so `4` is exceptional; with `(log 4)^Cs = 2`, `b = 3`: one prime (`7`) and
threshold `2/(log 4)^3 < 1`, so `4` is not exceptional (it would be with the exponent `Cs - 2`). The threshold is
taken at `h`, not at `H`: with `(log 2)^Cs = 3/2`, `b = 1`, the modulus `2` has one prime (`3`) and threshold
`(3/2)/(log 2)^3 > 1`, so `2` is exceptional for `H = 3`. -/
def ExcPin : Prop :=
  exc 3 3 4 = {1, 2} ∧ exc 3 3 2 = {1, 2} ∧ exc 3 3 (3 / 2) = {1} ∧
  4 ∈ exc 1 (Real.log 3 / Real.log (Real.log 4)) 4 ∧
  4 ∉ exc 3 (Real.log 2 / Real.log (Real.log 4)) 4 ∧
  2 ∈ exc 1 (Real.log (3 / 2) / Real.log (Real.log 2)) 3

end ModuliLow
