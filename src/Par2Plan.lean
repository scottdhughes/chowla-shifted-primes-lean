import Par2Defs

/-!
# Plan of Parity2: the intermediates (i)-(v) (statements only, no proofs)

Imports the frozen `Par2Defs` only (with it `ModuliDefs`, `FundLemmaDefs`, `BVDefs`). No pack file.
Notation: `X = ⌊x⌋₊`, `L = log x`, `N = #PP`.

The objects (one set, one density, one `z` for (i), (ii) and (iii)).
* `shiftNat ν p = p + ν` as a natural number: `((p : ℤ) + ν).toNat` (`0` when `p + ν ≤ 0`). This is, verbatim, the
 argument `((p : ℤ) + ν).toNat` of `Par2.Rough` and of `μ` inside `Par2.cnt` and `Par2.cntSq`. For `p ∈ PP ν x` there
 is no truncation: `p > |ν|`, so `p + ν ≥ 1` and `(shiftNat ν p : ℤ) = p + ν`.
* `PP ν x` = the primes `p` with `|ν| < p ≤ X`, as a `Finset ℕ`: the filter of `Icc 1 ⌊x⌋₊` (the base set of
 `Par2.cnt`) by `p.Prime ∧ ν.natAbs < p`. The `O(|ν|)` primes `p ≤ |ν|` are left out (step (0)); (iv) adds them back.
* `zc Z = ⌊Z⌋₊ + 1` as a real number: the INTEGER `z` of step (1); the same text as `ModuliAux.cutoff Z`, so the primes
 `< zc Z` are the primes `≤ Z` (`ModuliAux.primesLT_cutoff_eq`), and `Par2.Rough Z n` is "no prime `< zc Z` divides `n`"
 for `n ≥ 1` and `Z ≥ 0`.
* `dens ν q = 0` if `q ∣ ν`, `1/(q - 1)` otherwise (the same text as `SharpRough1554.density`). For even `ν`:
 `dens ν 2 = 0`; at the primes `q ≥ 3`, `0 ≤ dens ν q ≤ 1/(q - 1) < 1`.
* `V ν Z = FundLemma.V (dens ν) (zc Z) = ∏_{q ≤ Z prime} (1 - dens ν q)`.
* `R ν Z x = #{p ∈ PP : Rough Z (p + ν)}` (the rough count, step (3));
 `Sq ν Z x = #{p ∈ PP : Rough Z (p + ν), p + ν squarefree}`;
 `NSq ν Z x = #{p ∈ PP : Rough Z (p + ν), p + ν not squarefree}` (steps (6)-(8)).

The intermediates. Every constant is existential, chosen after `ν` (and the hypotheses) and BEFORE `x` and `Z`;
no sign condition on `C` (the root uses `|C|`); `c > 0` where a lower bound needs it. The numbers `e^(-2)` and `5/12`
appear as they are. Powers of `log x` are natural powers (`^ 3`, `^ 2`).
* (i) `RoughCount` (steps (0)-(3)) : `BV.BVIn → FundLemma.Lower → FundLemma.Upper → Moduli.BandEst →
 RoughCountBody`: for every even `ν ≠ 0` there are `C`, `x1` such that for every `x ≥ x1` and every real `Z`
 with `2 ≤ Z ≤ exp(L^{1/2})`: `N V (1 - e^(-2)) - C x/L^3 ≤ R ≤ N V (1 + e^(-2)) + C x/L^3`.
* (ii) `VBounds` (step (4)) : `Moduli.BandEst → VBoundsBody`: for every even `ν ≠ 0` there are `c > 0` and `C` with
 `c / log Z ≤ V ν Z ≤ C / log Z` for every real `Z ≥ 2`.
* (iii) `NonSq` (steps (6)-(8)) : `BV.BVIn → FundLemma.Upper → Moduli.BandEst → NonSqBody`: for every even `ν ≠ 0`
 there are `C`, `x2` such that for every `x ≥ x2` and every real `Z` with `2 ≤ Z ≤ exp(L^{1/2})`:
 `NSq ≤ (5/12)(1 + e^(-2)) N V + C x/L^2`.
* (iv) `Ident` (steps (0) and (10)), NO hypothesis: for every `ν`, `Z`, `x`:
 the sum of `Par2.MuRoughIn` (verbatim) `= cnt 1 - cnt (-1)` (in `ℝ`); `cntSq = cnt 1 + cnt (-1)`;
 `R = Sq + NSq`; `Sq ≤ cntSq ≤ Sq + |ν|`; `N ≤ π(X) ≤ N + |ν|` (all in `ℕ`).
* (v) `PrimeLower` (step (5)) : `Moduli.DyadicIn → PrimeLowerBody`: there are `c > 0`, `x5` with
 `c x / log x ≤ π(X)` for every `x ≥ x5`.

`Par2PlanRoot.main : RoughCount → VBounds → NonSq → Ident → PrimeLower → Par2.Main` uses these statements for
ARBITRARY witnesses; `Par2.MuRoughIn` enters as the sixth hypothesis of `Par2.Main` itself. Nothing else is assumed.

`PlanPin` (optional, for the audit) fixes `shiftNat`, `PP`, `zc`, `dens`, `V`, `R`, `Sq`, `NSq` at small values, for
shifts of both signs.
-/

namespace Par2Plan

open Finset

/-- `p + ν` as a natural number (`0` when `p + ν ≤ 0`): the argument used in `Par2.cnt`. -/
def shiftNat (ν : ℤ) (p : ℕ) : ℕ := ((p : ℤ) + ν).toNat

/-- `PP`: the primes `p` with `|ν| < p ≤ ⌊x⌋₊`. -/
noncomputable def PP (ν : ℤ) (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ ν.natAbs < p

/-- The integer `z = ⌊Z⌋₊ + 1` of the sieve (the text of `ModuliAux.cutoff`). -/
noncomputable def zc (Z : ℝ) : ℝ := ((⌊Z⌋₊ + 1 : ℕ) : ℝ)

/-- The density: `0` at the `q ∣ ν`, `1/(q - 1)` elsewhere (the text of `SharpRough1554.density`). -/
noncomputable def dens (ν : ℤ) (q : ℕ) : ℝ :=
  if (q : ℤ) ∣ ν then 0 else 1 / ((q : ℝ) - 1)

/-- `V = FundLemma.V g z` with `g = dens ν`, `z = zc Z`. -/
noncomputable def V (ν : ℤ) (Z : ℝ) : ℝ := FundLemma.V (dens ν) (zc Z)

open Classical in
/-- The rough count `R(Z) = #{p ∈ PP : Rough Z (p + ν)}`. -/
noncomputable def R (ν : ℤ) (Z x : ℝ) : ℕ :=
  ((PP ν x).filter fun p : ℕ => Par2.Rough Z (shiftNat ν p)).card

open Classical in
/-- `#{p ∈ PP : Rough Z (p + ν), p + ν squarefree}`. -/
noncomputable def Sq (ν : ℤ) (Z x : ℝ) : ℕ :=
  ((PP ν x).filter fun p : ℕ => Par2.Rough Z (shiftNat ν p) ∧ Squarefree (shiftNat ν p)).card

open Classical in
/-- `#{p ∈ PP : Rough Z (p + ν), p + ν not squarefree}`. -/
noncomputable def NSq (ν : ℤ) (Z x : ℝ) : ℕ :=
  ((PP ν x).filter fun p : ℕ => Par2.Rough Z (shiftNat ν p) ∧ ¬ Squarefree (shiftNat ν p)).card

/-! ## (i) Steps (0)-(3): the rough count, both sieve bounds -/

/-- For every even `ν ≠ 0` there are `C`, `x1` such that for every `x ≥ x1` and every real `Z` with
`2 ≤ Z ≤ exp((log x)^{1/2})`: `N V (1 - e^{-2}) - C x/L^3 ≤ R(Z) ≤ N V (1 + e^{-2}) + C x/L^3`. -/
def RoughCountBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ C x1 : ℝ, ∀ x : ℝ, x1 ≤ x → ∀ Z : ℝ, 2 ≤ Z →
    Z ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ((PP ν x).card : ℝ) * V ν Z * (1 - Real.exp (-2)) - C * x / Real.log x ^ 3 ≤ (R ν Z x : ℝ) ∧
      (R ν Z x : ℝ) ≤ ((PP ν x).card : ℝ) * V ν Z * (1 + Real.exp (-2)) + C * x / Real.log x ^ 3

/-- (i): from the Bombieri-Vinogradov theorem, both bounds of the fundamental lemma and the band estimate. -/
def RoughCount : Prop :=
  BV.BVIn → FundLemma.Lower → FundLemma.Upper → Moduli.BandEst → RoughCountBody

/-! ## (ii) Step (4): `V` on both sides -/

/-- For every even `ν ≠ 0` there are `c > 0` and `C` with `c / log Z ≤ V ≤ C / log Z` for every real `Z ≥ 2`. -/
def VBoundsBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ c C : ℝ, 0 < c ∧ ∀ Z : ℝ, 2 ≤ Z →
    c / Real.log Z ≤ V ν Z ∧ V ν Z ≤ C / Real.log Z

/-- (ii): from the band estimate. -/
def VBounds : Prop := Moduli.BandEst → VBoundsBody

/-! ## (iii) Steps (6)-(8): the non-squarefree rough values -/

/-- For every even `ν ≠ 0` there are `C`, `x2` such that for every `x ≥ x2` and every real `Z` with
`2 ≤ Z ≤ exp((log x)^{1/2})`: `#{p ∈ PP : Rough Z (p + ν), p + ν not squarefree} ≤ (5/12)(1 + e^{-2}) N V + C x/L^2`. -/
def NonSqBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ C x2 : ℝ, ∀ x : ℝ, x2 ≤ x → ∀ Z : ℝ, 2 ≤ Z →
    Z ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      (NSq ν Z x : ℝ) ≤
        5 / 12 * (1 + Real.exp (-2)) * ((PP ν x).card : ℝ) * V ν Z + C * x / Real.log x ^ 2

/-- (iii): from the Bombieri-Vinogradov theorem, the upper bound of the fundamental lemma and the band estimate. -/
def NonSq : Prop := BV.BVIn → FundLemma.Upper → Moduli.BandEst → NonSqBody

/-! ## (iv) Steps (0) and (10): identities and comparisons, no hypothesis -/

/-- For every `ν`, `Z`, `x`: the sum of `Par2.MuRoughIn` is `cnt 1 - cnt (-1)`; `cntSq = cnt 1 + cnt (-1)`;
`R = Sq + NSq`; `Sq ≤ cntSq ≤ Sq + |ν|`; `#PP ≤ π(⌊x⌋₊) ≤ #PP + |ν|`. -/
def Ident : Prop :=
  ∀ (ν : ℤ) (Z x : ℝ),
    (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Par2.atInt (Par2.muRough Z) ((p : ℤ) + ν)) =
        (Par2.cnt 1 ν Z x : ℝ) - (Par2.cnt (-1) ν Z x : ℝ) ∧
      Par2.cntSq ν Z x = Par2.cnt 1 ν Z x + Par2.cnt (-1) ν Z x ∧
      R ν Z x = Sq ν Z x + NSq ν Z x ∧
      Sq ν Z x ≤ Par2.cntSq ν Z x ∧ Par2.cntSq ν Z x ≤ Sq ν Z x + ν.natAbs ∧
      (PP ν x).card ≤ Nat.primeCounting ⌊x⌋₊ ∧ Nat.primeCounting ⌊x⌋₊ ≤ (PP ν x).card + ν.natAbs

/-! ## (v) Step (5): `π(x) ≫ x / log x` -/

/-- There are `c > 0` and `x5` with `c x / log x ≤ π(⌊x⌋₊)` for every `x ≥ x5`. -/
def PrimeLowerBody : Prop :=
  ∃ c x5 : ℝ, 0 < c ∧ ∀ x : ℝ, x5 ≤ x → c * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- (v): from the primes of dyadic intervals. -/
def PrimeLower : Prop := Moduli.DyadicIn → PrimeLowerBody

/-! ## Plan pin (optional) -/

/-- `shiftNat`: `7 + 2 = 9`, `7 - 6 = 1`, `5 - 6 ≤ 0` truncated to `0`. `PP`: `x = 14`, `ν = 2`: the primes of `(2, 14]`;
`ν = -6`: of `(6, 14]`; `x = 25/2`, `ν = 6`: of `(6, 12]`; `x = 2`, `ν = 2`: empty. `zc`: `⌊Z⌋₊ + 1`. `dens`: `0` at
`q ∣ ν` (`q = 2` for even `ν`; `q = 3 ∣ -6`), `1/(q-1)` elsewhere. `V` (primes `≤ Z`): `V 2 2 = 1`, `V 2 (5/2) = 1`,
`V 2 3 = 1/2`, `V 2 5 = (1/2)(3/4)`, `V 6 5 = 3/4`, `V (-6) 3 = 1`.
Counts. `x = 14`, `ν = 2` (`p + 2 = 5, 7, 9, 13, 15` on `PP = {3, 5, 7, 11, 13}`): `Z = 2`: `R = 5`, `Sq = 4`, `NSq = 1`
(`9`); `Z = 3`: `R = 3` (`9`, `15` drop out), `NSq = 0`; `Z = 5/2` as `Z = 2`. `x = 23`, `ν = 2`, `Z = 4` (`p + 2 = 5, 7,
9, 13, 15, 19, 21, 25`): `R = 5` (`5, 7, 13, 19, 25`), `NSq = 1` (`25`). `x = 14`, `ν = -6` (`p - 6 = 1, 5, 7`): `R = 3`,
`Sq = 3`. `x = 14`, `ν = 6` (`p + 6 = 13, 17, 19`; the prime `5 ≤ |ν|` with `5 + 6 = 11` is in `cntSq` but not in `PP`):
`Sq = 3`. -/
def PlanPin : Prop :=
  shiftNat 2 7 = 9 ∧ shiftNat (-6) 7 = 1 ∧ shiftNat (-6) 5 = 0 ∧
    PP 2 14 = {3, 5, 7, 11, 13} ∧ PP (-6) 14 = {7, 11, 13} ∧ PP 6 (25 / 2) = {7, 11} ∧ PP 2 2 = ∅ ∧
    zc 2 = 3 ∧ zc (5 / 2) = 3 ∧ zc 3 = 4 ∧
    dens 2 2 = 0 ∧ dens 2 3 = 1 / 2 ∧ dens (-6) 3 = 0 ∧ dens 6 5 = 1 / 4 ∧
    V 2 2 = 1 ∧ V 2 (5 / 2) = 1 ∧ V 2 3 = 1 / 2 ∧ V 2 5 = 3 / 8 ∧ V 6 5 = 3 / 4 ∧ V (-6) 3 = 1 ∧
    R 2 2 14 = 5 ∧ Sq 2 2 14 = 4 ∧ NSq 2 2 14 = 1 ∧ R 2 3 14 = 3 ∧ NSq 2 3 14 = 0 ∧ R 2 (5 / 2) 14 = 5 ∧
    R 2 4 23 = 5 ∧ NSq 2 4 23 = 1 ∧ R (-6) 2 14 = 3 ∧ Sq (-6) 2 14 = 3 ∧ Sq 6 2 14 = 3

end Par2Plan
