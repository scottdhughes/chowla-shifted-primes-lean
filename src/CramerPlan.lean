import CramerDefs
import MobPlan

/-!
# CramerPlan: the decomposition of the target of Cramer (Theorem thm:cramer)

the paper (sha256 f178a5fbc47e5ee2...), sec:amp, lines 208-276. Imports by name the frozen `CramerDefs`
(namespace `Cramer`: `CramerBody`, `Main`; through it `Cof2Defs` with `Cof2.Lw`, `Cof2.Cof2Body`, and `MobDefs`)
and the frozen `MobPlan` of Mobius, filed here byte for byte (through it `MobPlanDefs`, `AmpDefs`: the
bands `MobPlan.bands`, `MobPlan.Nstar`, `MobPlan.TData`, `MobPlan.bandPrimes`, `MobPlan.gam0`, `Amp.varpi`).
Only closed propositions; no new definitions, no proofs. `L = log x`.

Reused unchanged from `MobPlan` (statements and their closed proofs of Mobius):
`MobPlan.AmpBridge` (lem:amp (i)-(iii) for the bands, step 2 `f(N) F_T(N) = 𝔉_T(N)` with `ξ = f`, `γ = f ρ_T`,
the count of the `n` with a band prime squared dividing `a n + b`), `MobPlan.BandProduct` (step 5, from `VThree`),
`MobPlan.DyadicSum` (step 6, dyadic ranges, terms of modulus at most 1: applied to the terms divided by
`log x + cZ(w)`), `MobPlan.MarkedSplit` (the covering of `ϖ(N) < K` by the sets `T'`, and the numbers of sets).

New here:
* `MarkedTerm` : step 3 for one `K0`-set `T`, from `Cof2.Cof2Body` on a dyadic range `(y, 2y]`, with `θ' > θ`.
* `JointSieve` : step 4, the joint upper-bound sieve for a general sifting range `z` (one class `n ≡ 0` modulo the
 primes `p ≤ z`, one class `𝔞 n + ν ≡ 0` modulo the primes of a set `Q`, both classes for `p ∈ Q`, `p ≤ z`).
* `JointSieveA`, `JointSieveB` : its two instances, (4a) the model with `z = w`, (4b) the primes with `z = y^{1/10}`.
* `PrimePowers` : the prime powers in `Λ` (step 6). `CzLog` : `log z ≤ cZ(z)` and `cZ(w) ≪ log w`.
* `Params`, `Live` : the parameters of step 0 exist for every `0 < η < 1/2`; non-vacuity (the `w`-range, `N_* ≥ K`).
* `MarkedBound` : the integers with at least `K0` marked bands, on one dyadic range (steps 2-3, lem:amp (i)).
* `UnmarkedBound` : the integers with fewer than `K` marked bands, on one dyadic range (steps 4-5).
* `RangeBound` : the bound on one dyadic range, from the two (step 0 chooses the parameters).
`Cramer.Main` follows from `RangeBound`, `MobPlan.DyadicSum`, `PrimePowers` and `CzLog`.
-/

namespace CramerPlan

open Finset

/-- Step 3 for one `K0`-set `T` (lines 268-270). `Cof2.Cof2Body` with `A = Asv` gives `B` (depending on `Asv`
only); it is applied with the exponent `θ' > θ` at the scale `y`, `x^{1/2}/2 ≤ y ≤ x`, to the bands of `T`, cut
with `L = log x` and `θ` (so `c w_i ≤ L^θ ≤ (log y)^{θ'}` for large `x`), for `L^B ≤ w ≤ exp(L^{1/2})` (so
`(log y)^B ≤ w` after replacing `B` by `max B 0`, and `w ≤ exp((log y)^{1-κ})` for large `x`). -/
def MarkedTerm : Prop :=
  Cof2.Cof2Body →
  ∀ Asv : ℝ, 0 < Asv → ∃ B : ℝ,
    ∀ (c κ θ θ' : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → θ < θ' → 2 * θ' + 3 * κ < 1 → 1 ≤ fa →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
        ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data), T.card = K0 →
          MobPlan.TData x κ θ c T X →
        ∀ (ξ γ : ℕ → ℂ) (w : ℝ), (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
          ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
              (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
                TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
            C * y * Real.log x ^ (-Asv)

/-- Step 4, the joint upper-bound sieve for a general sifting range `z` (line 275, without Bombieri-Vinogradov).
`Q` is a finite set of primes `q > 2` not dividing `𝔞ν`; the sifted `n ∈ (Y1, Y2]` have no prime factor `p ≤ z`
and `𝔞 n + ν` has no prime factor in `Q`. Residue classes: `0` modulo `p ≤ z`, `p ∉ Q`; `-ν/𝔞` modulo `q ∈ Q`,
`q > z`; both (distinct) modulo `q ∈ Q`, `q ≤ z`. With `A = ∑_{p ≤ z} log p / p + ∑_{q ∈ Q} log q / q` (the sum
of `r_p log p / p`, `r_p` the number of classes) and `4 A ≤ log D`, the count is at most
`2 (Y2 - Y1) ∏_{p ≤ z} (1 - 1/p) ∏_{q ∈ Q} (1 - 1/q) + D (1 + log D)^6` (the true density
`∏ (1 - r_p/p)` is at most that product, since `1 - 2/q ≤ (1 - 1/q)^2`). -/
def JointSieve : Prop :=
  ∀ (Q : Finset ℕ) (fa : ℕ) (ν : ℤ) (z D : ℝ) (Y1 Y2 : ℕ),
    (∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬ (q : ℤ) ∣ (fa : ℤ) * ν) → 1 ≤ D →
    4 * (∑ p ∈ (Icc 1 ⌊z⌋₊).filter Nat.Prime, Real.log p / p + ∑ q ∈ Q, Real.log q / q) ≤ Real.log D →
    (((Ioc Y1 Y2).filter (fun n : ℕ => (∀ p ∈ (Icc 1 ⌊z⌋₊).filter Nat.Prime, ¬ p ∣ n) ∧
        ∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν)).card : ℝ) ≤
      2 * ((Y2 - Y1 : ℕ) : ℝ) * (∏ p ∈ (Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
          (∏ q ∈ Q, (1 - 1 / (q : ℝ))) +
        D * (1 + Real.log D) ^ 6

/-- Instance (4a) of `JointSieve`, the model: `Λ_w = cZ(w) 1_{(n, P(w)) = 1}` and `cZ(w) ∏_{p ≤ w} (1 - 1/p) = 1`.
On a dyadic range `(y, 2y]`, `x^{1/2}/2 ≤ y ≤ x`, for every set `W` of bands (cut with `L = log x`) and every
`w ≤ exp(L^{1/2})`: `∑ Λ_w(n) 1_{(𝔞n + ν, Π_W) = 1} ≤ C y ∏_{q ∣ Π_W} (1 - 1/q) + C y L^{-1}`. -/
def JointSieveA : Prop :=
  ∀ (c κ θ : ℝ) (fa : ℕ) (ν : ℤ), 2 ≤ c → 0 < κ → κ < θ → θ < 1 → 1 ≤ fa → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (W : Finset (Fin (MobPlan.Nstar x κ θ c))) (w : ℝ), w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
            ∀ q ∈ MobPlan.bandPrimes x κ θ c W, ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν), Cof2.Lw w n ≤
          C * y * (∏ q ∈ MobPlan.bandPrimes x κ θ c W, (1 - 1 / (q : ℝ))) + C * y * Real.log x ^ (-1 : ℝ)

/-- Instance (4b) of `JointSieve`, the primes (no Bombieri-Vinogradov): a prime of `(y, 2y]` has no prime factor
`p ≤ z = y^{1/10}`, every band prime is below `z`, and `∏_{p ≤ z} (1 - 1/p) ≤ 1 / log z`. On a dyadic range, for
every set `W` of bands: `∑_{p prime} (log p) 1_{(𝔞p + ν, Π_W) = 1} ≤ C y ∏_{q ∣ Π_W} (1 - 1/q) + C y L^{-1}`. -/
def JointSieveB : Prop :=
  ∀ (c κ θ : ℝ) (fa : ℕ) (ν : ℤ), 2 ≤ c → 0 < κ → κ < θ → θ < 1 → 1 ≤ fa → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ W : Finset (Fin (MobPlan.Nstar x κ θ c)),
        ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => n.Prime ∧
            ∀ q ∈ MobPlan.bandPrimes x κ θ c W, ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν), Real.log n ≤
          C * y * (∏ q ∈ MobPlan.bandPrimes x κ θ c W, (1 - 1 / (q : ℝ))) + C * y * Real.log x ^ (-1 : ℝ)

/-- The prime powers in `Λ` (step 6): `∑_{n ≤ N, n not prime} Λ(n) ≤ 2 N^{1/2} log N` for every `N`. -/
def PrimePowers : Prop :=
  ∀ N : ℕ, ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
    2 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N

/-- The constant of `Λ_w`: `log z ≤ cZ(z) = ∏_{p ≤ z} p/(p-1)` for `z ≥ 1` (the bound of type
`∑_{l ≤ z} μ²(l)/φ(l) ≥ log z`), and `cZ(w) ≤ C log w` for `w ≥ 2` (Mertens' product). -/
def CzLog : Prop :=
  (∀ z : ℝ, 1 ≤ z → Real.log z ≤ Rough.cZ z) ∧ ∃ C : ℝ, ∀ w : ℝ, 2 ≤ w → Rough.cZ w ≤ C * Real.log w

/-- Step 0 (lines 246-249): for every `0 < η < 1/2` there are `θ < θ'`, `κ`, `c` with `2θ' + 3κ < 1` (the
constraint of `Cof2.Cof2Body` at `θ'`) and `γ_0 = (θ - κ) log c / log(8c) > 1/2 - η`. -/
def Params : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ θ θ' κ c : ℝ, 2 ≤ c ∧ 0 < κ ∧ κ < θ ∧ θ < θ' ∧ 2 * θ' + 3 * κ < 1 ∧
    1 / 2 - η < MobPlan.gam0 c κ θ

/-- Non-vacuity: the range `L^{B_0} ≤ w ≤ exp(L^{1/2})` is non-empty for large `x`, whatever `B_0`; and for
`c ≥ 2`, `0 < κ < θ` and every `K`, `N_* ≥ K` for large `x` (so the `K0`-sets `T` exist). -/
def Live : Prop :=
  (∀ B0 : ℝ, ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → Real.log x ^ B0 ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ))) ∧
  (∀ (c κ θ : ℝ) (K : ℕ), 2 ≤ c → 0 < κ → κ < θ →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → K ≤ MobPlan.Nstar x κ θ c)

/-- The integers with at least `K0` marked bands, on one dyadic range (lines 251-254, 268-270): by lem:amp (i)
the indicator is `∑_{|T| = K0} F_T`, step 2 turns `f F_T` into `𝔉_T` except on the `n` with a band prime squared
dividing `𝔞n + ν` (counted trivially, weight at most `log 2y + cZ(w)`), and `MarkedTerm` at `Asv = 1` bounds each
of the at most `(N_* + 1)^{K0} ≤ L^{1/4}` sets (`MobPlan.BandProduct`, hence `VThree`; or directly
`N_* ≪ log L`). `B` is absolute: it comes from `Cof2.Cof2Body` at `A = 1`. -/
def MarkedBound : Prop :=
  Cof2.Cof2Body → Mob.VThree →
  ∃ B : ℝ, ∀ (c κ θ θ' : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → κ < θ → θ < θ' → 2 * θ' + 3 * κ < 1 → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (f : ℕ → ℂ) (w : ℝ), Mob.MultD f → Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
            (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
              (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) then
                Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) else 0)‖ ≤
          C * y * Real.log x ^ (-(3 / 4 : ℝ))

/-- The integers with fewer than `K` marked bands, on one dyadic range (line 275): absolutely, by the covering
`MobPlan.MarkedSplit` (b), the two instances of `JointSieve`, the prime powers, and `MobPlan.BandProduct`:
`∑ (Λ(n) + Λ_w(n)) 1_{ϖ(𝔞n + ν) < K} ≤ C y L^{-γ_0 + ε}`. -/
def UnmarkedBound : Prop :=
  Mob.VThree →
  ∀ (c κ θ : ℝ) (fa : ℕ) (ν : ℤ) (K : ℕ) (ε : ℝ), 2 ≤ c → 0 < κ → κ < θ → θ < 1 → 1 ≤ fa → ν ≠ 0 →
    0 < ε →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ w : ℝ, w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
            Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) < K),
          (ArithmeticFunction.vonMangoldt n + Cof2.Lw w n) ≤
        C * y * Real.log x ^ (-MobPlan.gam0 c κ θ + ε)

/-- The bound on one dyadic range `(y, 2y]`, `x^{1/2}/2 ≤ y ≤ x`, with the bands of `L = log x`: from
`MarkedBound`, `UnmarkedBound` (with `K = K0`, `ε = (γ_0 - 1/2 + η)/2`) and `Params`. `B` is absolute. -/
def RangeBound : Prop :=
  Cof2.Cof2Body → Mob.VThree →
  ∃ B : ℝ, ∀ (η : ℝ) (fa : ℕ) (ν : ℤ), 0 < η → η < 1 / 2 → 1 ≤ fa → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (f : ℕ → ℂ) (w : ℝ), Mob.MultD f → Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
            (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
              Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ ≤
          C * y * Real.log x ^ (-(1 / 2 : ℝ) + η)

end CramerPlan
