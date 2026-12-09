import ModuliLowDefs
import ModuliPlan

/-!
# Plan of ModuliLow: the four required intermediates (statements only, no proofs)

Imports the frozen `ModuliLowDefs` (with `FundLemmaDefs`, `ModuliDefs`, `BVDefs`) and the pack's `ModuliPlan` (filed
as a fixed module of its own; it is in the frozen closure of every node frozen in this file, so it is never passed with
`--file` for those nodes). Of `ModuliPlan` ONLY these are used, unchanged:
`W B x = (log x)^(max B 1)` (the sifting level), `cW B x = Moduli.Lw (W B x) 1` (the constant `c_W`),
`shifted ν h a p = a p h - ν` (an integer), `y1 ν h a x = (x + ν)/(a h)`, `y2 ν h a x = (2x + ν)/(a h)`
(the ends `P`, `P'` of the interval of the last prime); the proofs will also use `z`, `sieveS`, `density`.
Its `k, w, sigma, wLast, Y0, phi, moduli, Prefix, lastPrimes, …` belong to the OLD start `L^(k κ)` and are NOT used:
the new start `w_1 = F log L` (`L = log x`) is restated below under FRESH names (suffix `L`), so that a proof file may
`open ModuliPlan ModuliLowPlan` without ambiguity.

Parameters (route, step (1)). `K0 = N + 1` bands `Moduli.band 2 (wL N F x i)`, `i = 0, …, N`, with
`wL N F x i = F log L · 16^i` (`c = 2`, `t_i = i`, `8c = 16`), `sigmaL` = the sum of all `wL`, `wLastL` = the last,
`Y0L = exp((3/2) sigmaL)`, which is `L^(deltaL N F)` for `x > 1`, `deltaL N F = (3/2) F (16^(N+1) - 1)/15`,
`phiL = x / Y0L`. The moduli of the height `x` (step (2)): `phiL/2 < h ≤ ⌊phiL⌋`, `(h, ν) = 1`, `h + ν` odd.

* (i) `SieveL` : steps (3), (4), (6), (7): the sieve for ONE `(h, a')`, from `BV.BVIn`, `FundLemma.Lower`,
 `Moduli.BandEst` (the uniform dimension constant and nothing else from it).
* (ii) `ModelL` : step (8): the model's lower bound for EVERY `h` of the height `x`, from (i), `Moduli.DyadicIn`,
 `Moduli.BandEst`.
* (iii) `CountL` : step (9): the count at one height, from `ModuliLow.LowIn` and (ii).
* (iv) `CoverL` : step (10): the covering by the heights `2^j`, the doubling `h ↦ 2h` and the exponents, from the
 body of (iii) for ARBITRARY witnesses `N`, `F ≥ 1`, `m > 0`, `C`, `x1`, with `C_♯ = deltaL N F + 1`.

The root (`ModuliLow.Main` from (i)-(iv)) is a separate file.

Quantifiers. Every constant is existential. (i) and (ii) hold for EVERY `B` (it may be `≤ 0`), with a bound `F0` chosen
after `B` and BEFORE `N`, `F`, `ν`; then every `N`, every `F ≥ F0`, every `ν ≠ 0`; their constants and thresholds come
after `ν` and BEFORE `x`, `h` and the prefix `a'`. (iii) chooses `N` and `F` after `A` and BEFORE `ν` (this is the
uniformity of `C_♯` in `b`), and asserts `1 ≤ F`, which is all that (iv) needs about them; `m`, `C`, `x1` come after
`ν`. (iv) is stated for fixed numbers, so `C_♯ = deltaL N F + 1` visibly depends on `N` and `F` only.

Edges, all deliberate. `x` small: every statement is for `x ≥` a threshold. `Lw W 0 = c_W`: `sliceModelL` evaluates
`Lw` only at `(a' p h - ν).toNat` for `p ∈ lastPrimesL`, where `a' p h - ν > x`. `u' = 2u - ν/h`: `SliceL` records
`|ν| < a' h` (so `y2 > 2 y1 - 1`) and `y2 ≤ 5 Y0/a'` (the constant `5` of `ModuliPlanPatch`, not `4`). `K0 = 1`: `N = 0`,
`PrefixL 0 F x` has exactly one element, the empty tuple, with `prefixProdL = 1`. `h + ν` odd: in `moduliL`. `F ≤ 0`:
(i) and (ii) are for `F ≥ F0` with `F0` existential, (iii) asserts `1 ≤ F` and (iv) assumes it.
-/

namespace ModuliLowPlan

open Finset

/-! ## The parameters of the start `w_1 = F log L` -/

/-- The start of the bands, `w_1 = F log L`, `L = log x`. -/
noncomputable def startL (F x : ℝ) : ℝ := F * Real.log (Real.log x)

/-- `w_i = F log L · 16^i` for `i : Fin (N+1)`: the `K0 = N + 1` bands `Moduli.band 2 (wL N F x i)`. -/
noncomputable def wL (N : ℕ) (F x : ℝ) (i : Fin (N+1)) : ℝ := startL F x * (16 : ℝ) ^ i.val

/-- `Σ = ∑_{i ≤ N} w_i`. -/
noncomputable def sigmaL (N : ℕ) (F x : ℝ) : ℝ := ∑ i, wL N F x i

/-- The last band parameter `w_N = F log L · 16^N`. -/
noncomputable def wLastL (N : ℕ) (F x : ℝ) : ℝ := wL N F x (Fin.last N)

/-- `Y0 = exp((3/2) Σ)`; for `x > 1` it is `(log x)^(deltaL N F)`. -/
noncomputable def Y0L (N : ℕ) (F x : ℝ) : ℝ := Real.exp ((3 / 2 : ℝ) * sigmaL N F x)

/-- `φ(x) = x / Y0`. -/
noncomputable def phiL (N : ℕ) (F x : ℝ) : ℝ := x / Y0L N F x

/-- The exponent `δ = (3/2) F (16^(N+1) - 1)/15`, so that `Y0 = L^δ`; the corollary holds with `C_♯ = δ + 1`. -/
noncomputable def deltaL (N : ℕ) (F : ℝ) : ℝ := (3 / 2 : ℝ) * F * (((16 : ℝ) ^ (N+1) - 1) / 15)

open Classical in
/-- The moduli of the height `x` (route, step (2)): `φ/2 < h ≤ ⌊φ⌋`, `(h, ν) = 1`, `h + ν` odd. -/
noncomputable def moduliL (ν : ℤ) (N : ℕ) (F x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊phiL N F x⌋₊).filter fun h : ℕ =>
    phiL N F x / 2 < (h : ℝ) ∧ Nat.Coprime h ν.natAbs ∧ Odd ((h : ℤ) + ν)

/-- The prefixes `a'`: one prime from each of the first `N` bands. For `N = 0` there is one, the empty tuple. -/
def PrefixL (N : ℕ) (F x : ℝ) :=
  (i : Fin N) → {p : ℕ // p ∈ Moduli.band 2 (wL N F x i.castSucc)}

/-- The product of the primes of a prefix (`1` for `N = 0`). -/
noncomputable def prefixProdL (N : ℕ) (F x : ℝ) (a : PrefixL N F x) : ℕ := ∏ i, (a i).val

/-- The primes `p` of the last band with `x < a p h - ν ≤ 2x`. -/
noncomputable def lastPrimesL (ν : ℤ) (N : ℕ) (F x : ℝ) (h a : ℕ) : Finset ℕ :=
  (Moduli.band 2 (wLastL N F x)).filter fun p : ℕ =>
    x < (ModuliPlan.shifted ν h a p : ℝ) ∧ (ModuliPlan.shifted ν h a p : ℝ) ≤ 2 * x

/-- The model count of one `(h, a')`, weight one: `∑_{p ∈ lastPrimesL} Λ_W(a' p h - ν)`, `W = W B x`
(that is, `c_W` times the number of these `p` with `a' p h - ν` free of primes `≤ W`). -/
noncomputable def sliceModelL (ν : ℤ) (N : ℕ) (B F x : ℝ) (h a : ℕ) : ℝ :=
  ∑ p ∈ lastPrimesL ν N F x h a, Moduli.Lw (ModuliPlan.W B x) (ModuliPlan.shifted ν h a p).toNat

/-- The model mass at `h`: the real part of `S_h(Λ_W)`, `W = W B x`, over the `N + 1` bands `band 2 (wL N F x i)`. -/
noncomputable def massL (ν : ℤ) (N : ℕ) (B F x : ℝ) (h : ℕ) : ℝ :=
  (Moduli.Sh (N+1) 2 (wL N F x) (fun n : ℕ => ((Moduli.Lw (ModuliPlan.W B x) n : ℝ) : ℂ)) ν x h).re

/-- The primes `p ≡ -ν (mod h)` with `x < p ≤ 2x` (the class is over the integers). -/
noncomputable def primesAt (ν : ℤ) (x : ℝ) (h : ℕ) : Finset ℕ :=
  (Icc 1 ⌊2 * x⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ -ν [ZMOD (h : ℤ)] ∧ x < (p : ℝ)

open Classical in
/-- The moduli of the height `x` with FEWER than `m Y0 / (L log L)` primes `p ≡ -ν (mod h)` in `(x, 2x]`. -/
noncomputable def lowSet (ν : ℤ) (N : ℕ) (F m x : ℝ) : Finset ℕ :=
  (moduliL ν N F x).filter fun h : ℕ =>
    ((primesAt ν x h).card : ℝ) < m * Y0L N F x / (Real.log x * Real.log (Real.log x))

/-! ## (i) Steps (3), (4), (6), (7): the sieve for one `(h, a')` -/

/-- The geometry of one `(h, a')` (route, step (3)), handed to (ii) so that (ii) does not reopen it. All endpoints
are real. With `P = y1`, `P' = y2`: `P ≥ 2`; `w_N ≤ log P`; `log P' ≤ 2 w_N`; `Y0/(2a') ≤ P`; `P' ≤ 5 Y0/a'`;
`|ν| < a' h` (so `P' > 2P - 1`); and the primes of the last band with `x < a' p h - ν ≤ 2x` are exactly the primes
of `(P, P']`. -/
def SliceL (ν : ℤ) (N : ℕ) (F x : ℝ) (h a : ℕ) : Prop :=
  0 < a ∧ 2 ≤ ModuliPlan.y1 ν h a x ∧
  wLastL N F x ≤ Real.log (ModuliPlan.y1 ν h a x) ∧
  Real.log (ModuliPlan.y2 ν h a x) ≤ 2 * wLastL N F x ∧
  Y0L N F x / (2 * (a : ℝ)) ≤ ModuliPlan.y1 ν h a x ∧
  ModuliPlan.y2 ν h a x ≤ 5 * Y0L N F x / (a : ℝ) ∧
  (ν.natAbs : ℝ) < (a : ℝ) * h ∧
  ∀ p : ℕ, p ∈ lastPrimesL ν N F x h a ↔
    p.Prime ∧ ModuliPlan.y1 ν h a x < (p : ℝ) ∧ (p : ℝ) ≤ ModuliPlan.y2 ν h a x

/-- For every `B` there is `F0` such that for every `N`, every `F ≥ F0` and every `ν ≠ 0` there are `E ≥ 0` and `xs`
such that for every `x ≥ xs`, every `h` of the height `x` and every prefix `a'`: the geometry `SliceL` holds, and,
with `X` the number of primes of `(P, P']`,
`X/2 - E c_W P' / (log P')^3 ≤ ∑_{p ∈ (P, P'] prime} Λ_W(a' p h - ν)`
(the fundamental lemma at level `z^s`, the remainder by `BVIn` at `A = 3` and the two heights `P'`, `P`, and
`c_W V(z) ≥ 1`; in the route `F0 = 3 s max(B, 1) + 3`, `E = 2 K2`). -/
def SieveBodyL : Prop :=
  ∀ B : ℝ, ∃ F0 : ℝ, ∀ (N : ℕ) (F : ℝ), F0 ≤ F → ∀ ν : ℤ, ν ≠ 0 →
    ∃ E xs : ℝ, 0 ≤ E ∧ ∀ x : ℝ, xs ≤ x →
      ∀ h ∈ moduliL ν N F x, ∀ a : PrefixL N F x,
        SliceL ν N F x h (prefixProdL N F x a) ∧
        ((lastPrimesL ν N F x h (prefixProdL N F x a)).card : ℝ) / 2 -
            E * ModuliPlan.cW B x * ModuliPlan.y2 ν h (prefixProdL N F x a) x /
              Real.log (ModuliPlan.y2 ν h (prefixProdL N F x a) x) ^ 3 ≤
          sliceModelL ν N B F x h (prefixProdL N F x a)

/-- (i): from the Bombieri-Vinogradov theorem, the fundamental lemma and the band estimate. -/
def SieveL : Prop := BV.BVIn → FundLemma.Lower → Moduli.BandEst → SieveBodyL

/-! ## (ii) Step (8): the model's lower bound for every `h` of the height `x` -/

/-- For every `B` there is `F0` such that for every `N`, every `F ≥ F0` and every `ν ≠ 0` there are `m > 0` and `x2`
such that for every `x ≥ x2` and EVERY `h` of the height `x`: `m Y0 / log L ≤ Re S_h(Λ_W)`, `W = W B x`
(in the route `m = c0 / (16 · 32^N F)`). -/
def ModelBodyL : Prop :=
  ∀ B : ℝ, ∃ F0 : ℝ, ∀ (N : ℕ) (F : ℝ), F0 ≤ F → ∀ ν : ℤ, ν ≠ 0 →
    ∃ m x2 : ℝ, 0 < m ∧ ∀ x : ℝ, x2 ≤ x →
      ∀ h ∈ moduliL ν N F x, m * Y0L N F x / Real.log (Real.log x) ≤ massL ν N B F x h

/-- (ii): from (i), primes in dyadic intervals and the band estimate. -/
def ModelL : Prop := SieveBodyL → Moduli.DyadicIn → Moduli.BandEst → ModelBodyL

/-! ## (iii) Step (9): the count at one height -/

/-- The body of (iii) at fixed `A`, `N`, `F`: for every `ν ≠ 0` there are `m > 0`, `C`, `x1` such that for every
`x ≥ x1` all but `C φ(x) L^(-A-1)` of the moduli of the height `x` have at least `m Y0 / (L log L)` primes
`p ≡ -ν (mod h)` in `(x, 2x]`. No sign is asserted for `C`. -/
def CountAtL (A : ℝ) (N : ℕ) (F : ℝ) : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∃ m C x1 : ℝ, 0 < m ∧ ∀ x : ℝ, x1 ≤ x →
    ((lowSet ν N F m x).card : ℝ) ≤ C * phiL N F x * Real.log x ^ (-A - 1)

/-- For every `A > 0` there are `N` and `F ≥ 1`, chosen BEFORE `ν`, with the body `CountAtL A N F`
(in the route: `B`, `K0`, `C_♭0` from `LowIn` at `A + 2`, `c = 2`, `θ = 1/4`, `κ = 1/10`; `N = K0 - 1`;
`F = max(C_♭0, F0(B), 1)` with `F0` from (ii)). -/
def CountBodyL : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (N : ℕ) (F : ℝ), 1 ≤ F ∧ CountAtL A N F

/-- (iii): from Theorem thm:low (`LowIn`) and (ii). -/
def CountL : Prop := ModuliLow.LowIn → ModelBodyL → CountBodyL

/-! ## (iv) Step (10): all moduli -/

/-- For every `A > 0`, `N`, `F ≥ 1`, `b ≠ 0`, `m > 0`, `C1`, `x1`: if for every `x ≥ x1` at most `C1 φ(x) L^(-A-1)`
moduli of the height `x` (with `ν = -b`) have fewer than `m Y0 / (L log L)` primes `p ≡ b (mod h)` in `(x, 2x]`, then
`#exc b (δ + 1) H ≤ C H (log H)^(-A)` for `H ≥ H0`, with `δ = deltaL N F`. -/
def CoverL : Prop :=
  ∀ A : ℝ, 0 < A → ∀ (N : ℕ) (F : ℝ), 1 ≤ F → ∀ b : ℤ, b ≠ 0 → ∀ m C1 x1 : ℝ, 0 < m →
    (∀ x : ℝ, x1 ≤ x → ((lowSet (-b) N F m x).card : ℝ) ≤ C1 * phiL N F x * Real.log x ^ (-A - 1)) →
    ∃ C H0 : ℝ, ∀ H : ℝ, H0 ≤ H →
      ((ModuliLow.exc b (deltaL N F + 1) H).card : ℝ) ≤ C * H * Real.log H ^ (-A)

/-! ## Pin on the plan's own definitions (optional; not used by the root) -/

/-- At `x = exp(e)` (so `log x = e`, `log log x = 1`): `w_1 = 2 · 16 = 32` for `F = 2`, `N = 1`; `Σ = 1 + 16 = 17` and
`Y0 = exp(51/2) = (log x)^δ` with `δ = 51/2` for `F = 1`, `N = 1`. With `F = 0` (so `Y0 = 1`, `φ = x`) at `x = 10`:
the moduli are `5 < h ≤ 10` with `(h, ν) = 1` and `h + ν` odd: `{6, 8, 10}` for `ν = 1` (the upper end is included),
`{8, 10}` for `ν = -3` (`6` is not coprime to `|ν|`), `{7, 9}` for `ν = 2` (`5` is excluded: the lower end is strict).
`primesAt`: `p ≡ -ν (mod 4)` in `(x, 2x]`: `{7, 11}` for `ν = 1`, `x = 6`; none for `ν = -1`, `x = 6`; `{11}` for
`x = 7` (the lower end is strict); `{7, 11}` for `x = 11/2` (the upper end `11 = 2x` is included). -/
def PlanPinL : Prop :=
  wL 1 2 (Real.exp (Real.exp 1)) 1 = 32 ∧
  sigmaL 1 1 (Real.exp (Real.exp 1)) = 17 ∧
  Y0L 1 1 (Real.exp (Real.exp 1)) = Real.exp (51 / 2) ∧
  deltaL 1 1 = 51 / 2 ∧
  Y0L 1 1 (Real.exp (Real.exp 1)) = Real.log (Real.exp (Real.exp 1)) ^ deltaL 1 1 ∧
  moduliL 1 0 0 10 = {6, 8, 10} ∧ moduliL (-3) 0 0 10 = {8, 10} ∧ moduliL 2 0 0 10 = {7, 9} ∧
  primesAt 1 6 4 = {7, 11} ∧ primesAt (-1) 6 4 = ∅ ∧ primesAt 1 7 4 = {11} ∧ primesAt 1 (11 / 2) 4 = {7, 11}

end ModuliLowPlan
