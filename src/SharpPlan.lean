import SharpDefs

/-!
# Plan of Sharp: the three required intermediates (statements only, no proofs)

Imports the frozen `SharpDefs` only (with it `ModuliDefs`, `BVDefs`, `FundLemmaDefs`). No pack file.
Notation: `X = ⌊x⌋₊`, `L = log x`.

The objects.
* `shiftNat ν q = q - ν` as a natural number: `((q : ℤ) - ν).toNat` (`0` when `q - ν ≤ 0`). For `q ∈ Qset ν x`
 and `x ≥ 2|ν|` there is no truncation: `q > x/2 ≥ |ν|`, so `q - ν ≥ 1`. Every statement below is for `x` beyond an
 existential threshold, so the prover may take it `≥ 2|ν|`.
* `m^2 - ν` as a natural number is `shiftNat ν (m ^ 2) = (((m ^ 2 : ℕ) : ℤ) - ν).toNat`, the same function. On
 `Mset ν x` there is no truncation: the filter itself asks `1 ≤ m^2 - ν`.
* `Qset ν x` = the primes `q` with `x/2 < q ≤ X + ν`, as a `Finset ℕ`: the `q` of `Icc 1 (X + ν).toNat` that are
 prime with `x/2 < q` (real comparison). For `q ≥ 1`, `q ≤ (X + ν).toNat` iff `(q : ℤ) ≤ X + ν`; the set is empty
 when `X + ν ≤ 0`. `ν` is any nonzero integer (either sign) here and in (i), (ii).
* `Mset ν x` = the integers `m ≥ 1` with `1 ≤ m^2 - ν ≤ X`, as a `Finset ℕ`: the filter of `Icc 1 (X + ν).toNat`; the
 range holds all of them, since `m ≤ m^2 ≤ X + ν`. (The same text as `SharpAvg1551.rootSet ⌊x⌋₊ ν` of n17.)
* `cw w = Moduli.Lw w 1 = ∏_{p ≤ w prime} p/(p-1)` (`= 1` for `w < 2`, negative `w` included).
* `Rough w n` : every prime factor of `n` is `> w`: the same text as the indicator inside `Moduli.Lw`, so that
 `Moduli.Lw w n = cw w · 1[Rough w n]`. For `w < 2` every `n` is `Rough`.
* `aw w n = (log n) 1[n prime] - Moduli.Lw w n`, the weight of the second sentence.

The intermediates.
* (i) `Avg` (steps (1)-(2), NO hypothesis): for every `ν ≠ 0` there is `x1` such that for every `x ≥ x1`, every
 `a : ℕ → ℝ` and every `s : ℕ → ℝ` with `s q ∈ {1, -1}` for `q ∈ Qset ν x`, there is `f` with
 `Sharp.SignMult f` and
 `∑_{q ∈ Q} a(q - ν) s(q) - ∑_{m ∈ M} |a(m^2 - ν)| ≤ Re ∑_{n ∈ Icc 1 X} a(n) atInt f (n + ν)`,
 with `q - ν = shiftNat ν q` and `m^2 - ν = shiftNat ν (m ^ 2)`.
 The sum on the right is, verbatim, `Sharp.mobSum f ν x` at `a n = ((μ n : ℤ) : ℝ)` (after
 `Complex.ofReal_intCast`), and `Sharp.cramDiff f w ν x` at `a = aw w` (after `Finset.sum_filter`,
 `Finset.sum_sub_distrib`); `SharpPlanRoot.wsum_mu`, `.wsum_aw` prove both. So both roots consume (i) as it
 stands, with their own `a` and `s`; the construction of `f` is not reopened.
* (ii) `SqfreeShift` (step (4)) : `BV.BVIn → Moduli.DyadicIn → SqfreeShiftBody`, with
 `SqfreeShiftBody`: for every `ν ≠ 0` there are `c > 0` and `x2` such that for every `x ≥ x2`,
 `c x / L ≤ #{q ∈ Qset ν x : q - ν squarefree}`.
* (iii) `RoughShift` (steps (5)-(7)) : `BV.BVIn → FundLemma.Lower → Moduli.DyadicIn → Moduli.BandEst →
 RoughShiftBody`, with `RoughShiftBody`: for every EVEN `ν ≠ 0` there are `c > 0`, `C`, `x3` such that for every
 `x ≥ x3` and EVERY real `w ≤ exp(L^{1/2})` (no lower limit: `w < 2` and negative `w` included):
 `c x / L ≤ cw w · #{q ∈ Qset ν x : Rough w (q - ν)}`, and `cw w ≤ C (L^{1/2} + 1)`, and
 `cw w ≤ |aw w (q - ν)|` for every `q ∈ Qset ν x` with `Rough w (q - ν)`.

Quantifiers. Every constant is existential (`c`, `C` and the thresholds `x1`, `x2`, `x3`), chosen after `ν` and
BEFORE `x` and `w`; in (i) `x1` is also chosen before `a` and `s`. `C` has no sign condition (the root does not need
one). `SharpPlanRoot.main1 : Avg → SqfreeShift → Sharp.Main1` and `SharpPlanRoot.main2 : Avg → RoughShift →
Sharp.Main2` use these statements for ARBITRARY witnesses; nothing else is assumed.

`PlanPin` (optional, for the audit) fixes `Qset`, `Mset`, `shiftNat`, `cw`, `aw`, `Rough` at small values, for shifts
of both signs.

Existing local proofs (n16, n17; not frozen, not through the gate). `shiftNat` has the text of `SharpAvg1551.back` (n17)
and of `SharpSquare1552.shift` (n16); `Mset ν x` has the text of `SharpAvg1551.rootSet ⌊x⌋₊ ν`; `Qset ν x` is the set
counted in `SharpSquare1552.squarefree_shifted_primes_explicit` before its squarefree condition, and has the members
of `SharpAvg1551.Q ν x` (`SharpAvg1551.mem_Q`). So (i) follows from `SharpAvg1551.averaging` after rewriting
`SharpAvg1551.Q ν x = Qset ν x`, and (ii) from `SharpSquare1552.squarefree_shifted_primes_explicit` after
`Finset.filter_filter`.
-/

namespace SharpPlan

open Finset

/-- `q - ν` as a natural number (`0` when `q - ν ≤ 0`). -/
def shiftNat (ν : ℤ) (q : ℕ) : ℕ := ((q : ℤ) - ν).toNat

/-- `Q`: the primes `q` with `x/2 < q ≤ ⌊x⌋₊ + ν`. -/
noncomputable def Qset (ν : ℤ) (x : ℝ) : Finset ℕ :=
  (Icc 1 (((⌊x⌋₊ : ℕ) : ℤ) + ν).toNat).filter fun q : ℕ => q.Prime ∧ x / 2 < (q : ℝ)

/-- The integers `m ≥ 1` with `1 ≤ m^2 - ν ≤ ⌊x⌋₊`. -/
noncomputable def Mset (ν : ℤ) (x : ℝ) : Finset ℕ :=
  (Icc 1 (((⌊x⌋₊ : ℕ) : ℤ) + ν).toNat).filter fun m : ℕ =>
    1 ≤ ((m ^ 2 : ℕ) : ℤ) - ν ∧ ((m ^ 2 : ℕ) : ℤ) - ν ≤ ((⌊x⌋₊ : ℕ) : ℤ)

/-- `c_w = Λ_w(1) = ∏_{p ≤ w} p/(p-1)`. -/
noncomputable def cw (w : ℝ) : ℝ := Moduli.Lw w 1

/-- `n` has no prime factor `≤ w` (the indicator inside `Moduli.Lw`). -/
def Rough (w : ℝ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, w < (p : ℝ)

/-- `a_w(n) = (log n) 1[n prime] - Λ_w(n)`. -/
noncomputable def aw (w : ℝ) (n : ℕ) : ℝ := (if n.Prime then Real.log (n : ℝ) else 0) - Moduli.Lw w n

/-! ## (i) Steps (1)-(2): the averaging lemma, no hypothesis -/

/-- For every `ν ≠ 0` there is `x1` such that for every `x ≥ x1`, every weight `a` and every choice of signs `s` on
`Qset ν x`, some multiplicative `f : ℕ → {±1}` has
`∑_{q ∈ Q} a(q - ν) s(q) - ∑_{m ∈ M} |a(m^2 - ν)| ≤ Re ∑_{n ≤ x} a(n) f(n + ν)`. -/
def Avg : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x → ∀ a s : ℕ → ℝ,
    (∀ q ∈ Qset ν x, s q = 1 ∨ s q = -1) →
      ∃ f : ℕ → ℂ, Sharp.SignMult f ∧
        (∑ q ∈ Qset ν x, a (shiftNat ν q) * s q) - ∑ m ∈ Mset ν x, |a (shiftNat ν (m ^ 2))| ≤
          (∑ n ∈ Icc 1 ⌊x⌋₊, ((a n : ℝ) : ℂ) * Sharp.atInt f ((n : ℤ) + ν)).re

/-! ## (ii) Step (4): squarefree shifted primes -/

open Classical in
/-- For every `ν ≠ 0` there are `c > 0` and `x2` with `c x / log x ≤ #{q ∈ Q : q - ν squarefree}` for `x ≥ x2`. -/
def SqfreeShiftBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∃ c x2 : ℝ, 0 < c ∧ ∀ x : ℝ, x2 ≤ x →
    c * x / Real.log x ≤ (((Qset ν x).filter fun q : ℕ => Squarefree (shiftNat ν q)).card : ℝ)

/-- (ii): from the Bombieri-Vinogradov theorem and the primes of dyadic intervals. -/
def SqfreeShift : Prop := BV.BVIn → Moduli.DyadicIn → SqfreeShiftBody

/-! ## (iii) Steps (5)-(7): rough shifted primes, every `w ≤ exp(L^{1/2})` -/

open Classical in
/-- For every even `ν ≠ 0` there are `c > 0`, `C`, `x3` such that for every `x ≥ x3` and every real
`w ≤ exp((log x)^{1/2})`: `c x / log x ≤ c_w #{q ∈ Q : q - ν has no prime factor ≤ w}`, `c_w ≤ C ((log x)^{1/2} + 1)`,
and `c_w ≤ |a_w(q - ν)|` for every `q ∈ Q` with `q - ν` free of prime factors `≤ w`. -/
def RoughShiftBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ c C x3 : ℝ, 0 < c ∧ ∀ x : ℝ, x3 ≤ x → ∀ w : ℝ,
    w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      c * x / Real.log x ≤ cw w * (((Qset ν x).filter fun q : ℕ => Rough w (shiftNat ν q)).card : ℝ) ∧
      cw w ≤ C * (Real.log x ^ (1 / 2 : ℝ) + 1) ∧
      ∀ q ∈ Qset ν x, Rough w (shiftNat ν q) → cw w ≤ |aw w (shiftNat ν q)|

/-- (iii): from the Bombieri-Vinogradov theorem, the fundamental lemma, the primes of dyadic intervals and the band
estimate. -/
def RoughShift : Prop :=
  BV.BVIn → FundLemma.Lower → Moduli.DyadicIn → Moduli.BandEst → RoughShiftBody

/-! ## Plan pin (optional) -/

open Classical in
/-- `x = 10`: `Q = {7, 11}` for `ν = 1` (the upper end `X + ν = 11` is included), `Q = {7}` for `ν = -3` (primes of
`(5, 7]`); `x = 14`, `ν = 2`: `Q = {11, 13}` (the lower end `x/2 = 7` is excluded); `x = 21/2`, `ν = -5`: `Q` is empty
(`X + ν = 5 < 21/4`). `M` at `x = 10`: `{2, 3}` for `ν = 2` (`m^2 - ν = 2, 7`), `{2, 3}` for `ν = 1` (`m = 1` gives
`0`, left out), `{1, 2}` for `ν = -3` (`4, 7`; `m = 3` gives `12 > 10`). `shiftNat 2 7 = 5`, `shiftNat (-3) 7 = 10`,
`shiftNat 9 7 = 0` (truncated); `shiftNat 2 (3 ^ 2) = 7`, `shiftNat (-3) (1 ^ 2) = 4`. `c_2 = 2`, `c_3 = 3`, `c_{3/2} = 1`,
`c_{-1} = 1`. `a_2(5) = log 5 - 2`, `a_2(9) = -2`, `a_2(4) = 0`, `a_{3/2}(4) = -1`, `a_{-1}(7) = log 7 - 1`.
`Rough`: `9` at `w = 2` but not at `w = 3`; `4` at `w = -1` but not at `w = 2`; `1` always. At `x = 10`, `ν = 2`
(`q - ν = 5, 9`): the `q` with `q - ν` squarefree: `{7}`; with `q - ν` free of primes `≤ 3`: `{7}`; `≤ 2`: `{7, 11}`. -/
def PlanPin : Prop :=
  Qset 1 10 = {7, 11} ∧ Qset (-3) 10 = {7} ∧ Qset 2 14 = {11, 13} ∧ Qset (-5) (21 / 2) = ∅ ∧
    Mset 2 10 = {2, 3} ∧ Mset 1 10 = {2, 3} ∧ Mset (-3) 10 = {1, 2} ∧
    shiftNat 2 7 = 5 ∧ shiftNat (-3) 7 = 10 ∧ shiftNat 9 7 = 0 ∧ shiftNat 2 (3 ^ 2) = 7 ∧ shiftNat (-3) (1 ^ 2) = 4 ∧
    cw 2 = 2 ∧ cw 3 = 3 ∧ cw (3 / 2) = 1 ∧ cw (-1) = 1 ∧
    aw 2 5 = Real.log 5 - 2 ∧ aw 2 9 = -2 ∧ aw 2 4 = 0 ∧ aw (3 / 2) 4 = -1 ∧ aw (-1) 7 = Real.log 7 - 1 ∧
    Rough 2 9 ∧ ¬ Rough 3 9 ∧ Rough (-1) 4 ∧ ¬ Rough 2 4 ∧ (∀ w : ℝ, Rough w 1) ∧
    (Qset 2 10).filter (fun q : ℕ => Squarefree (shiftNat 2 q)) = {7} ∧
    (Qset 2 10).filter (fun q : ℕ => Rough 3 (shiftNat 2 q)) = {7} ∧
    (Qset 2 10).filter (fun q : ℕ => Rough 2 (shiftNat 2 q)) = {7, 11}

end SharpPlan
