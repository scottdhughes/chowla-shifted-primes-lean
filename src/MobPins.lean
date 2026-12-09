import MobDefs
import MertensV3

/-!
# Pins for Mobius (the paper lines 60-81, 208-292; the goal's step 2). Statements only; no proofs.

Imports the frozen `MobDefs` (namespace `Mob`; through it `CofDefs`, `VsumDefs` and the cofactor chain) and the
frozen `MertensV3` (namespace `MertensV3`, the audited V3 of Mertens; through it `MertensCoreDefs`),
both by name. Closed `Prop`s only: no new shared definition, no proof. Every name below is a frozen one:
`Mob.MultD`, `Mob.atInt`, `Mob.VThree`, `Mob.MobBody`, `Cof.MobType`, `MertensV3.V3`, `MertensV3.CorePins`,
`Band.VsumPins`. `μ` and `λ` are Mathlib's `ArithmeticFunction.moebius` and `ArithmeticFunction.liouville`
(both `ℤ`-valued), cast to `ℂ` as in `Cof.MobType` and in the frozen cofactor pins `CofPins.MobMu`,
`CofPins.MobLiouville`: `fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)` and the same for `liouville`.
`L = log x`.

* `MultDMuLiouville` : `μ` and `λ` are `Mob.MultD`, each is `-1` at every prime; `μ 4 = 0`, `λ 4 = 1`, and both
 vanish at `0` (so the two functions are the ones meant, and they differ).
* `AtIntPin` : `atInt f m = 0` for `m ≤ 0` and `atInt f m = f m.toNat` for `m > 0`; at a positive natural `n`,
 `atInt f n = f n`; values at `0`, `-3`, `5`.
* `MobTypeMultD` : a `MultD` function `g` with `g p = -1` for every prime `p` with `Z < p`, where
 `Z = exp((log x)^(1-κ))` at the same `x`, `κ` as the arguments of `Cof.MobType`, satisfies
 `Cof.MobType x κ g g`. Every real `x`, `κ`.
* `MobTypeScale` : the form step 3 uses. For `0 < κ < η < 1` and `δ > 0` there is `x1` such that for `x ≥ x1` and
 every real `x'` with `δ log x ≤ log x'`: `exp(L^(1-η)) ≤ exp((log x')^(1-κ))`, and every `MultD` function `g`
 with `g p = -1` for every prime `p > exp(L^(1-η))` (the hypothesis of `Mob.MobBody`, word for word) satisfies
 `Cof.MobType x' κ g g`.
* `VThreeV3` : `MertensV3.V3` is `Band.VsumPins ∧ MertensV3.CorePins ∧ Mob.VThree`: its third part is `Mob.VThree`.
* `MuMuTwo` : `Mob.MobBody` at `f = g = μ`, `a1 = a2 = 1`, `b1 = 0`, `b2 = 2`: its left side is the integer
 `∑_{1 ≤ n ≤ x} μ(n) μ(n+2)`, and `Mob.MobBody` gives `|∑_{1 ≤ n ≤ x} μ(n) μ(n+2)| ≤ C x L^(-1/2+η)` for every
 `0 < η < 1/2`.
* `LiveFun` : non-vacuity of the function hypotheses of `Mob.MobBody` and `Mob.ChowBody`: at every `x`, `η` the
 function `μ` (and `λ`) meets the large-prime hypothesis, and `MultD` holds for `μ`, `λ`, the constant `1` and
 every Dirichlet character (so `f` arbitrary with `g = μ` is not an empty class); the parameter hypotheses hold at
 `η = 1/4`, `(a1, a2, b1, b2) = (1, 1, 0, 2)`.
* `LiveStep0` : the parameters of step 0 exist for every admissible `η`: with `θ = 1/2 - η/4` there are `κ`, `c`,
 `θ'` with `0 < κ < min(κ0, η/4)`, `κ0 = min(θ, (1-2θ)/3)`, `c ≥ 2`, `γ0 = (θ-κ) log c / log(8c) > 1/2 - η`,
 `2θ + 3κ < 1`, and the exponent `θ' > θ` at which `Cof.CofBody` is applied, `2θ' + 3κ < 1`; for `0 < η < 1`
 the same with `2 γ0 > 1 - η` (the two-class sieve of thm:chowla).
* `LiveBands` : for `c ≥ 2`, `0 < κ < θ < θ'`, every `K0`, `C_♭`, `δ > 0`, `B`, for all large `x`: the first `K0`
 standard bands `w_i = L^κ (8c)^i` (`i = 0, 1, ...`) have `c w_i ≤ L^θ` (so `N_* ≥ K0`), and every `K0`-set of
 bands with `c w_i ≤ L^θ`, listed increasingly, meets the band hypotheses of `Cof.CofBody` (ratio `8c` between
 consecutive members, `C_♭ log log x' ≤ w_i`, `c w_i ≤ (log x')^θ'`) at every scale `x'` with
 `δ log x ≤ log x' ≤ B log x`, and each of its bands `(e^{w_i}, e^{c w_i}]` contains a prime.
-/

namespace MobPins

open Finset

/-- `μ` and `λ` are multiplicative with values in the unit disc, and `-1` at every prime. -/
def MultDMuLiouville : Prop :=
  Mob.MultD (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) ∧
  Mob.MultD (fun n : ℕ => ((ArithmeticFunction.liouville n : ℤ) : ℂ)) ∧
  (∀ p : ℕ, p.Prime →
    ((ArithmeticFunction.moebius p : ℤ) : ℂ) = -1 ∧ ((ArithmeticFunction.liouville p : ℤ) : ℂ) = -1) ∧
  ((ArithmeticFunction.moebius 4 : ℤ) : ℂ) = 0 ∧ ((ArithmeticFunction.liouville 4 : ℤ) : ℂ) = 1 ∧
  ((ArithmeticFunction.moebius 0 : ℤ) : ℂ) = 0 ∧ ((ArithmeticFunction.liouville 0 : ℤ) : ℂ) = 0

/-- `atInt f m` is `0` at nonpositive integers and `f m.toNat` at positive ones. -/
def AtIntPin : Prop :=
  (∀ (f : ℕ → ℂ) (m : ℤ), m ≤ 0 → Mob.atInt f m = 0) ∧
  (∀ (f : ℕ → ℂ) (m : ℤ), 0 < m → Mob.atInt f m = f m.toNat) ∧
  (∀ (f : ℕ → ℂ) (n : ℕ), 1 ≤ n → Mob.atInt f (n : ℤ) = f n) ∧
  (∀ f : ℕ → ℂ, Mob.atInt f 0 = 0 ∧ Mob.atInt f (-3) = 0 ∧ Mob.atInt f 5 = f 5)

/-- A `MultD` function that is `-1` at every prime above `Z = exp((log x)^(1-κ))` is of Möbius type with
`g0 = g`, at that `x` and `κ`. -/
def MobTypeMultD : Prop :=
  ∀ (x κ : ℝ) (g : ℕ → ℂ), Mob.MultD g →
    (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - κ)) < (p : ℝ) → g p = -1) →
    Cof.MobType x κ g g

/-- Step 3: the hypothesis of `Mob.MobBody` at `x` gives `Cof.MobType x' κ g g` at every scale `x'` with
`δ log x ≤ log x'`, for `0 < κ < η < 1`, `δ > 0` and `x` large; the cutoffs compare as
`exp(L^(1-η)) ≤ exp((log x')^(1-κ))`. -/
def MobTypeScale : Prop :=
  ∀ η κ δ : ℝ, 0 < κ → κ < η → η < 1 → 0 < δ →
    ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x → ∀ x' : ℝ, δ * Real.log x ≤ Real.log x' →
      Real.exp (Real.log x ^ (1 - η)) ≤ Real.exp (Real.log x' ^ (1 - κ)) ∧
      ∀ g : ℕ → ℂ, Mob.MultD g →
        (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - η)) < (p : ℝ) → g p = -1) →
        Cof.MobType x' κ g g

/-- The audited V3 of Mertens is the two pin packages and `Mob.VThree`. -/
def VThreeV3 : Prop :=
  MertensV3.V3 ↔ (Band.VsumPins ∧ MertensV3.CorePins ∧ Mob.VThree)

/-- `Mob.MobBody` at `f = g = μ`, `a1 = a2 = 1`, `b1 = 0`, `b2 = 2`: the sum of `μ(n) μ(n+2)`. -/
def MuMuTwo : Prop :=
  (∀ x : ℝ,
    ∑ n ∈ Icc 1 ⌊x⌋₊,
        Mob.atInt (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (((1 : ℕ) : ℤ) * (n : ℤ) + 0) *
          Mob.atInt (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (((1 : ℕ) : ℤ) * (n : ℤ) + 2) =
      (((∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.moebius n * ArithmeticFunction.moebius (n + 2) : ℤ)) : ℂ)) ∧
  (Mob.MobBody → ∀ η : ℝ, 0 < η → η < 1 / 2 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      |(((∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.moebius n * ArithmeticFunction.moebius (n + 2) : ℤ)) : ℝ)| ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η))

/-- Non-vacuity of the function hypotheses of `Mob.MobBody` and `Mob.ChowBody`. -/
def LiveFun : Prop :=
  ((0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧ 1 ≤ (1 : ℕ) ∧ ((1 : ℕ) : ℤ) * 2 ≠ ((1 : ℕ) : ℤ) * 0) ∧
  Mob.MultD (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) ∧
  Mob.MultD (fun n : ℕ => ((ArithmeticFunction.liouville n : ℤ) : ℂ)) ∧
  Mob.MultD (fun _ : ℕ => (1 : ℂ)) ∧
  (∀ (q : ℕ) (χ : DirichletCharacter ℂ q), Mob.MultD (fun n : ℕ => χ (n : ZMod q))) ∧
  ∀ x η : ℝ, ∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - η)) < (p : ℝ) →
    ((ArithmeticFunction.moebius p : ℤ) : ℂ) = -1 ∧ ((ArithmeticFunction.liouville p : ℤ) : ℂ) = -1

/-- The parameters of step 0 exist for every admissible `η` (`θ = 1/2 - η/4`): thm:mobius, then thm:chowla. -/
def LiveStep0 : Prop :=
  (∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ κ c θ' : ℝ,
    0 < κ ∧ κ < min (min (1 / 2 - η / 4) ((1 - 2 * (1 / 2 - η / 4)) / 3)) (η / 4) ∧ 2 ≤ c ∧
    1 / 2 - η < (1 / 2 - η / 4 - κ) * Real.log c / Real.log (8 * c) ∧
    2 * (1 / 2 - η / 4) + 3 * κ < 1 ∧ 1 / 2 - η / 4 < θ' ∧ 2 * θ' + 3 * κ < 1) ∧
  (∀ η : ℝ, 0 < η → η < 1 → ∃ κ c θ' : ℝ,
    0 < κ ∧ κ < min (min (1 / 2 - η / 4) ((1 - 2 * (1 / 2 - η / 4)) / 3)) (η / 4) ∧ 2 ≤ c ∧
    1 - η < 2 * ((1 / 2 - η / 4 - κ) * Real.log c / Real.log (8 * c)) ∧
    2 * (1 / 2 - η / 4) + 3 * κ < 1 ∧ 1 / 2 - η / 4 < θ' ∧ 2 * θ' + 3 * κ < 1)

/-- `N_* ≥ K0` for large `x`, and every `K0`-set of standard bands meets the band hypotheses of `Cof.CofBody`
at every scale `x'` with `δ log x ≤ log x' ≤ B log x`; each of its bands contains a prime. -/
def LiveBands : Prop :=
  ∀ c κ θ θ' : ℝ, 2 ≤ c → 0 < κ → κ < θ → θ < θ' →
    ∀ (K0 : ℕ) (Cflat δ B : ℝ), 0 < δ →
      ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
        (∀ i : ℕ, i < K0 → c * (Real.log x ^ κ * (8 * c) ^ i) ≤ Real.log x ^ θ) ∧
        ∀ t : Fin K0 → ℕ, StrictMono t →
          (∀ i : Fin K0, c * (Real.log x ^ κ * (8 * c) ^ t i) ≤ Real.log x ^ θ) →
          ∀ x' : ℝ, δ * Real.log x ≤ Real.log x' → Real.log x' ≤ B * Real.log x →
            (∀ i j : Fin K0, (i : ℕ) + 1 = (j : ℕ) →
              8 * c * (Real.log x ^ κ * (8 * c) ^ t i) ≤ Real.log x ^ κ * (8 * c) ^ t j) ∧
            (∀ i : Fin K0, Cflat * Real.log (Real.log x') ≤ Real.log x ^ κ * (8 * c) ^ t i) ∧
            (∀ i : Fin K0, c * (Real.log x ^ κ * (8 * c) ^ t i) ≤ Real.log x' ^ θ') ∧
            (∀ i : Fin K0, ∃ p : ℕ, p.Prime ∧ Real.exp (Real.log x ^ κ * (8 * c) ^ t i) < (p : ℝ) ∧
              (p : ℝ) ≤ Real.exp (c * (Real.log x ^ κ * (8 * c) ^ t i)))

end MobPins
