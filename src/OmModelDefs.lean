import SqModelDefs
import MobPlanDefs

/-!
# Frozen definitions for OmModel (the paper: the marked comparisons used for `Ω(p + 2) = k`)

the paper (sha256 f178a5fbc47e5ee2...): Lemma lem:model, second statement (eq:markedmodel), lines 388-391, for
`f = z^Ω` with `|z| = 1` and `ν = 2`, proof lines 396-404; the marked part of the proof of Theorem thm:cramer with an
arbitrary power of `log x` (lines 251-254, 271-275, and the use at line 480: "Lemma lem:amp and (eq:cofactorg) give
`∑ (Λ − Λ_w)(n) f(N) 1_{ϖ(N) ≥ K_0} ≪ X L^{−2}`, as in the proof of Theorem thm:cramer").

Imports the frozen `SqModelDefs` (namespace `SqModel`: the model weight `vw`; through it the 38 chain files, among
them `WeightedDefs`, `TruncDefs`, `SqTwistDefs`, `Cof2Plan`, `Cof2PlanB`, `TypeIDefs`, `MobDefs`) and the frozen
`MobPlanDefs` (namespace `MobPlan`: the bands `bands x κ θ c` cut with `L = log x`; through it `AmpDefs`:
`Amp.varpi`, the number of marked bands). Only definitions; no proofs. `L = log x`, `Λ_w = Cof2.Lw w`,
`Ω = ArithmeticFunction.cardFactors`, `ϖ(N) = Amp.varpi (MobPlan.bands x κ θ c) N`, `d_C = TypeI.tau C`.

* `zOm z n = z^{Ω(n)}` (`= 1` at `n = 0` and `n = 1`).
* `OmTwistBody` : the sums of `z^Ω` twisted by a character with conductor `≠ 1`, uniformly in `|z| = 1` and in the
 modulus: `|∑_{N ≤ Y} z^{Ω(N)} χ(N)| ≤ C q Y (log Y)^{−A}` for every `Y ≥ 2`. `C` depends on `A` only.
* `MarkedCofBody` : the integers with at least `K_0` marked bands, primes against the model, on one dyadic range
 `(y, 2y]` with `x^{1/2}/2 ≤ y ≤ x`, with ANY power of `L`: for every `C ≥ 1` and `A > 0` there is `B`, and for the
 band parameters `c, κ, θ < θ'` (`2θ' + 3κ < 1`) and `𝔞` there is `K_0`, such that for multiplicative `f` with
 `|f| ≤ d_C` on the positive integers and `L^B ≤ w ≤ exp(L^{1/2})`
 `|∑_{y<n≤2y} (Λ − Λ_w)(n) f(𝔞n+ν) 1_{ϖ(𝔞n+ν) ≥ K_0}| ≤ K y L^{−A}`.
 This is the text of `WCPlan.MarkedBound` of WCram (which has the exponent `−1 + ε`) with `−A`.
 ORDER: `C`, `A`, then `B`, then `c, κ, θ, θ', 𝔞`, then `K_0`, then `ν`, then `K, x0`; `y, f, w` after `x`.
* `MarkedModelBody` : (eq:markedmodel) for `f = z^Ω`, `ν = 2`, on one dyadic range, uniformly in `|z| = 1`: for
 every `A > 0`, band parameters `c, κ, θ` (`2θ + 3κ < 1`) and EVERY `K_0 ≥ 1` there are `B_1, K, x0` such that for
 `x ≥ x0`, `x^{1/2}/2 ≤ y ≤ x`, `|z| = 1` and `L^{B_1} ≤ w ≤ exp(L^{1/2})`
 `|∑_{y<n≤2y} Λ_w(n) z^{Ω(n+2)} 1_{ϖ(n+2) ≥ K_0} − ∑_{y<n≤2y, n odd} z^{Ω(n+2)} v_w(n+2) 1_{ϖ(n+2) ≥ K_0}| ≤ K y L^{−A}`,
 `v_w = SqModel.vw 2 w`. The paper has `𝔯 = rad(2ν) = 2`, so `(N − ν, 𝔯) = 1` is "`n` odd"; it sums over
 `x < n ≤ 2x` with bands cut at `x`, here the range is `(y, 2y]` inside `[x^{1/2}/2, 2x]` with the bands of `x`
 (what line 480 uses: `X ∈ [x/L^3, x]`). ORDER: `B_1, K, x0` after `A, c, κ, θ, K_0`; `y, z, w` after `x`. (The
 paper says that `B_1` does not depend on `K_0`; that is not asserted here and is not needed.)
* Targets: `MainOmTwist`, `MainMarkedCof`, `MainMarkedModel`. Their hypotheses are statements of earlier
 stages, each audited: prime sums twisted by a primitive character (`Sq.PsiBody`, SqTwist, from
 [Iwaniec-Kowalski, Corollary 5.29]); the second bound of (eq:cofactorg) (`Trunc.Body2`), the moment of `d_C`
 (`Trunc.DCMoment`) and `V = log c + o(1)` (`Mob.VThree`); Lemma lem:typeI and (eq:ap), (U1), and from
 Cofactor2 the Type I evaluation for the model weight (`Cof2Plan.T12TypeI`), the model as a truncated
 Type I form (`Cof2PlanB.ModelTypeI`) and two Mertens bounds (`Cof2Plan.PrimeBounds`).
* Pins: `ZOmPin`, `ZOmMultD`, `ShiftPin`.
-/

namespace OmModel

open Finset

/-- `z^{Ω(n)}`, `Ω` the number of prime factors counted with multiplicity. -/
noncomputable def zOm (z : ℂ) (n : ℕ) : ℂ := z ^ ArithmeticFunction.cardFactors n

/-- Sums of `z^Ω` twisted by a character with conductor `≠ 1`, uniformly in `|z| = 1`. -/
def OmTwistBody : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → χ.conductor ≠ 1 →
    ∀ z : ℂ, ‖z‖ = 1 → ∀ Y : ℝ, 2 ≤ Y →
      ‖∑ N ∈ Icc 1 ⌊Y⌋₊, zOm z N * χ N‖ ≤ C * (q : ℝ) * Y * Real.log Y ^ (-A)

/-- The integers with at least `K_0` marked bands, primes against the model, with any power of `L`
(lines 251-254, 271-275, 480). -/
def MarkedCofBody : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ θ' : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → κ < θ → θ < θ' → 2 * θ' + 3 * κ < 1 → 1 ≤ fa →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
        ∀ (f : ℕ → ℂ) (w : ℝ), Weighted.MultC f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ)) →
          Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
          ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
              (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
                (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) then
                  Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) else 0)‖ ≤
            K * y * Real.log x ^ (-A)

/-- (eq:markedmodel), lines 388-391, for `f = z^Ω`, `ν = 2`, on one dyadic range, uniformly in `|z| = 1`. -/
def MarkedModelBody : Prop :=
  ∀ (A c κ θ : ℝ) (K0 : ℕ), 0 < A → 2 ≤ c → 0 < κ → κ < θ → 2 * θ + 3 * κ < 1 → 1 ≤ K0 →
    ∃ B1 K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (z : ℂ) (w : ℝ), ‖z‖ = 1 → Real.log x ^ B1 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
            (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
              ((Cof2.Lw w n : ℝ) : ℂ) * zOm z (n + 2) else 0) -
          ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
            (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
              zOm z (n + 2) * ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) else 0)‖ ≤
          K * y * Real.log x ^ (-A)

/-- TARGET: twisted sums of `z^Ω` from twisted prime sums. -/
def MainOmTwist : Prop := Sq.PsiBody → OmTwistBody

/-- TARGET: the marked part of the proof of Theorem thm:cramer with any power of `L`. -/
def MainMarkedCof : Prop := Trunc.Body2 → Trunc.DCMoment → Mob.VThree → MarkedCofBody

/-- TARGET: (eq:markedmodel) for `z^Ω`, `ν = 2`. -/
def MainMarkedModel : Prop :=
  TypeI.TypeIBody → TypeI.ApBody → EngineAsm.VIn → Cof2Plan.T12TypeI → Cof2PlanB.ModelTypeI →
    Cof2Plan.PrimeBounds → Mob.VThree → Sq.PsiBody → MarkedModelBody

/-- PIN: values of `zOm`, complete multiplicativity on the positive integers, and modulus `1` for `|z| = 1`. -/
def ZOmPin : Prop :=
  (∀ z : ℂ, zOm z 0 = 1 ∧ zOm z 1 = 1 ∧ zOm z 2 = z ∧ zOm z 12 = z ^ 3 ∧ zOm z 45 = z ^ 3) ∧
  (∀ (z : ℂ) (m n : ℕ), m ≠ 0 → n ≠ 0 → zOm z (m * n) = zOm z m * zOm z n) ∧
  (∀ (z : ℂ) (n : ℕ), ‖z‖ = 1 → ‖zOm z n‖ = 1)

/-- PIN: for `|z| = 1`, `z^Ω` is multiplicative with values in the unit disc (`Mob.MultD`), multiplicative in
the sense of `Weighted.MultC`, and at most `d_1 = 1` in modulus. -/
def ZOmMultD : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → Mob.MultD (zOm z) ∧ Weighted.MultC (zOm z) ∧
    ∀ n : ℕ, 1 ≤ n → ‖zOm z n‖ ≤ (TypeI.tau 1 n : ℝ)

/-- PIN: the indexing. `((n : ℤ) + 2).toNat = n + 2`; `Mob.atInt f (n + 2) = f (n + 2)`; "`n` odd" is the filter
`Nat.Coprime n (Cof2Plan.M0 1 2)` of `Cof2Plan.TI` and `Cof2Plan.MT`; `n` odd iff `n + 2` odd; and
`Cof2Plan.M0 1 2 = 4`. -/
def ShiftPin : Prop :=
  (∀ n : ℕ, ((1 : ℕ) : ℤ) * (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) ∧ (((n : ℤ) + 2).toNat = n + 2)) ∧
  (∀ (f : ℕ → ℂ) (n : ℕ), Mob.atInt f (((1 : ℕ) : ℤ) * (n : ℤ) + 2) = f (n + 2)) ∧
  (∀ n : ℕ, Odd n ↔ Nat.Coprime n (Cof2Plan.M0 1 2)) ∧
  (∀ n : ℕ, Odd n ↔ Odd (n + 2)) ∧
  Cof2Plan.M0 1 2 = 4

end OmModel
