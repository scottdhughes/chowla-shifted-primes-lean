import WeightedPlan
import MobPlanDefs

/-!
# WCramPlan: the new intermediates of WCram (Theorems thm:weighted and thm:divisor, the form of
Theorem thm:cramer; the paper lines 87-92, 102-104, 123-134, 245-276, 340-350)

Imports by name the frozen `WeightedPlan` (namespace `WPlan`; through it `WeightedDefs`, `TruncDefs`,
`CramerDefs`, `MobDefs`, `Cof2Defs`, `TypeIDefs` and the rest of the chain) and the frozen `MobPlanDefs`
(namespace `MobPlan`; through it `AmpDefs`). It does NOT import `CramerPlan`, `MobPlan` or `TruncPlan`: the two
statements taken from `CramerPlan` and `TruncPlan` are restated here with the same bodies. Fresh namespace
`WCPlan`. Only closed propositions; NO new definition, no proof. `L = log x`, `d_C = TypeI.tau C`,
`N = 𝔞n + ν`, `Λ_w = Cof2.Lw w`, `cZ = Rough.cZ`, `𝔉_T = TypeI.Fb X (sig ξ) γ`, `Z = exp(∑_{q≤x} F(q)/q)`.

The statements follow the top-level audit's route, steps (0)-(7) of the stage goal.
* (2) `MarkedTerm` : the marked term from `Trunc.Body2` (generalises `CramerPlan.MarkedTerm`). `Body2` at `C` and
 `A = Asv` gives `B`; it is applied at the scale `y` (`x^{1/2}/2 ≤ y ≤ x`) with the exponent `θ' > θ` to the
 bands of `T`, cut with `L` and `θ`. ORDER: `C`, `Asv`, then `B`, then `c, κ, θ, θ', 𝔞`, then `K0`, then `ν`,
 then `K, x0`; `y, T, X, ξ, γ, w` after `x`. `B` is existential: a proof takes `max B_Body2 0`, so that
 `(log y)^{B_Body2} ≤ L^{max B 0} ≤ w` (no separate hypothesis `w ≥ 1`).
* (3) `MarkedBound` : the integers with at least `K0` marked bands, on one dyadic range (generalises
 `CramerPlan.MarkedBound`): `|∑ (Λ − Λ_w)(n) f(N) 1_{ϖ(N) ≥ K0}| ≤ K y L^{−1+ε}` for multiplicative `f` with
 `|f| ≤ d_C` on the positive integers. ORDER: `C`, then `B` (the `B` of (2) at `Asv = 1`), then
 `c, κ, θ, θ', ε, 𝔞`, then `K0`, then `ν`, then `K, x0`; `y, f, w` after `x`.
* (4) `UnmarkedBound` : the integers with fewer than `K0` marked bands, on one dyadic range, absolutely:
 `∑ (Λ + Λ_w)(n) |f(N)| 1_{ϖ(N) < K0} ≤ K y L^{−1 − δγ0 + E0(θ−κ)/log(8c) + ε} Z` for every nonnegative
 multiplicative `F ≤ d_C` with (eq:density) and `|f| ≤ F`, `3 ≤ w ≤ y` (the range of `WPlan.UnmarkedW` at
 the scale `y`). The exponent is left general; `WRootW1234.exponent_unmarked` turns it into `−1 − δ/2 + η`
 for the parameters of `WRootW1234.parametersW`. ORDER: `K, x0` before `x`; `y, F, δ, f, w` after it.
* (5) `RangeBound` : the bound on one dyadic range, `‖∑ (Λ − Λ_w)(n) f(N)‖ ≤ K y L^{−1−δ/2+η} Z`, from (3),
 (4), `WPlan.DensityTotal` and the parameters of step (0). ORDER as in `Weighted.WCramBody`: `C`, then `B`,
 then `E0, η, 𝔞, ν`, then `K, x0`; `y, F, δ, f, w` after `x`.
* `PrimePowers` : `CramerPlan.PrimePowers` restated (same body): `∑_{n ≤ N, n not prime} Λ(n) ≤ 2 N^{1/2} log N`.
* `CZLog` : `TruncPlan.CZLog` restated (same body): `cZ(w) ≤ D L` whenever `L ≥ 1` and `w ≤ e^L`.
* (7) `DivSharp` : `Weighted.WCramBody` at `F = d_C`, `δ = C` gives thm:divisor in the form of thm:cramer with
 the sharper exponent `C/2 − 1 + η` (the remark of line 134); `Weighted.DivCramBody` has `C(1/2 + η) − 1`.
 ORDER as in `Weighted.DivCramBody`: `B0` after `C` only.

Roots (drafted, not statements here): `Weighted.MainWCram` from `RangeBound`, `WPlan.DyadicW`,
`WPlan.DensityTotal`, `WPlan.DCFacts`, `PrimePowers`, `CZLog` (generalises `CramerRoot.main_of`);
`Weighted.MainDCram` from `DivSharp`. Reused unchanged: `WPlan.DCFacts`, `AmpW`, `CoeffBounds`, `TwiceDiv`,
`UnmarkedW`, `DensityBands`, `DensityTotal`, `DyadicW`, `DensityDC`, `ExpDC` (frozen in `WeightedPlan`) and
`MobPlan.AmpBridge`, `BandProduct`, `MarkedSplit` (frozen in `MobPlan`).
-/

namespace WCPlan

open Finset

/-- (2) The marked term from `Trunc.Body2` (generalises `CramerPlan.MarkedTerm`): for one `K0`-set `T`, on a
dyadic range `(y, 2y]` with `x^{1/2}/2 ≤ y ≤ x`, for `|ξ(p)| ≤ C` at every natural `p`, `|γ(h)| ≤ d_C(h)` for
`h ≥ 1` and `L^B ≤ w ≤ exp(L^{1/2})`. `Trunc.Body2` (at `C`, `A = Asv`) is applied at the scale `y` with the
exponent `θ' > θ`: `c w_i ≤ L^θ ≤ (log y)^{θ'}`, `(log y)^{B} ≤ w` and `w ≤ exp(L^{1/2}) ≤ exp((log y)^{1−κ})` for
large `x`. `B` depends on `C` and `Asv` only. -/
def MarkedTerm : Prop :=
  Trunc.Body2 →
  ∀ C : ℕ, 1 ≤ C → ∀ Asv : ℝ, 0 < Asv → ∃ B : ℝ,
    ∀ (c κ θ θ' : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → θ < θ' → 2 * θ' + 3 * κ < 1 → 1 ≤ fa →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
        ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data), T.card = K0 →
          MobPlan.TData x κ θ c T X →
        ∀ (ξ γ : ℕ → ℂ) (w : ℝ), (∀ p : ℕ, ‖ξ p‖ ≤ (C : ℝ)) →
          (∀ h : ℕ, 0 < h → ‖γ h‖ ≤ (TypeI.tau C h : ℝ)) →
          Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
          ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
              (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
                TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
            K * y * Real.log x ^ (-Asv)

/-- (3) The integers with at least `K0` marked bands, on one dyadic range (generalises
`CramerPlan.MarkedBound`): by `MobPlan.AmpBridge` (i) the indicator is `∑_{|T| = K0} F_T`; `WPlan.AmpW` (a) turns
`f F_T` into `𝔉_T` (with `ξ = f 1_{prime}`, `γ = f ρ_T`) except on the `n` for which a prime of a band of `T`
divides `N` twice, where the difference is at most `(1 + C^{K0}) d_C(N)` (`WPlan.AmpW` (b)), the weight at most
`log 2y + cZ(w) ≪ L` (`CZLog`) and `∑ d_C(N) ≪ y exp(−L^κ/3)` (`WPlan.TwiceDiv`); (2) at `Asv = 1` bounds each
`T`, and there are at most `(N_* + 1)^{K0} ≤ L^ε` sets (`MobPlan.BandProduct`). `B` depends on `C` only. -/
def MarkedBound : Prop :=
  Trunc.Body2 → Trunc.DCMoment → Mob.VThree →
  ∀ C : ℕ, 1 ≤ C → ∃ B : ℝ,
    ∀ (c κ θ θ' ε : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → κ < θ → θ < θ' → 2 * θ' + 3 * κ < 1 → 0 < ε → 1 ≤ fa →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
        ∀ (f : ℕ → ℂ) (w : ℝ), Weighted.MultC f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ)) →
          Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
          ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
              (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
                (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) then
                  Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) else 0)‖ ≤
            K * y * Real.log x ^ (-1 + ε)

/-- (4) The integers with fewer than `K0` marked bands, on one dyadic range, absolutely (replaces
`CramerPlan.UnmarkedBound`): if `ϖ(N) < K0` then `N` is coprime to the primes of the bands outside some `T'` with
`|T'| < K0` (`MobPlan.MarkedSplit` (b)); `WPlan.UnmarkedW` at the scale `y` (weights `Λ` and `Λ_w`, `3 ≤ w ≤ y`),
`WPlan.DensityBands`, at most `(N_* + 1)^{K0} ≤ L^ε` sets `T'` (`MobPlan.MarkedSplit` (c),
`MobPlan.BandProduct`), and `log y ≥ L/3`. The constants depend on `C, c, κ, θ, E0, 𝔞, ν, K0, ε` only. -/
def UnmarkedBound : Prop :=
  Trunc.BrunBody → Trunc.DCClass → Mob.VThree →
  ∀ (C : ℕ) (c κ θ E0 : ℝ) (fa : ℕ) (ν : ℤ) (K0 : ℕ) (ε : ℝ), 1 ≤ C → 2 ≤ c → 0 < κ → κ < θ → θ < 1 →
    0 ≤ E0 → 1 ≤ fa → ν ≠ 0 → 0 < ε →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (F : ℕ → ℝ) (δ : ℝ) (f : ℕ → ℂ) (w : ℝ),
        Trunc.MultNN F → (∀ n : ℕ, 1 ≤ n → F n ≤ (TypeI.tau C n : ℝ)) → 0 ≤ δ → δ ≤ (C : ℝ) →
        Weighted.Density F δ E0 x → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ F n) → 3 ≤ w → w ≤ y →
        ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
            Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) < K0),
          (ArithmeticFunction.vonMangoldt n + Cof2.Lw w n) * ‖Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ ≤
        K * y * Real.log x ^ (-1 - δ * MobPlan.gam0 c κ θ + E0 * (θ - κ) / Real.log (8 * c) + ε) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ))

/-- (5) The bound on one dyadic range `(y, 2y]`, `x^{1/2}/2 ≤ y ≤ x`, bands of `L = log x`: from (3) and (4) with
the parameters of step (0) (`WRootW1234.parametersW`, `ε = η/16`, the `K0` of (3) in (4)), the exponent
bookkeeping `WRootW1234.exponent_unmarked`, and `WPlan.DensityTotal` (`Z ≥ e^{−E0} (L/log 2)^δ`, so the marked
part `K y L^{−1+η/16}` is at most `K e^{E0} y L^{−1−δ/2+η} Z`). `B` depends on `C` only. -/
def RangeBound : Prop :=
  Trunc.Body2 → Trunc.BrunBody → Trunc.DCClass → Trunc.DCMoment → Mob.VThree →
  ∀ C : ℕ, 1 ≤ C → ∃ B : ℝ, ∀ (E0 η : ℝ) (fa : ℕ) (ν : ℤ), 0 ≤ E0 → 0 < η → η < 1 / 2 → 1 ≤ fa → ν ≠ 0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (F : ℕ → ℝ) (δ : ℝ) (f : ℕ → ℂ) (w : ℝ),
        Trunc.MultNN F → (∀ n : ℕ, 1 ≤ n → F n ≤ (TypeI.tau C n : ℝ)) → 0 ≤ δ → δ ≤ (C : ℝ) →
        Weighted.Density F δ E0 x → Weighted.MultC f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ F n) →
        Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
            (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
              Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ ≤
          K * y * Real.log x ^ (-1 - δ / 2 + η) *
            Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ))

/-- `CramerPlan.PrimePowers` (Cramer), restated with the same body: the prime powers in `Λ` (step (6)),
`∑_{n ≤ N, n not prime} Λ(n) ≤ 2 N^{1/2} log N` for every `N`. -/
def PrimePowers : Prop :=
  ∀ N : ℕ, ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
    2 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N

/-- `TruncPlan.CZLog` (Trunc), restated with the same body: `cZ(w) ≤ D L` whenever `L ≥ 1` and
`w ≤ e^L` (so `Λ_w ≤ cZ(w) ≤ D L` for `w ≤ exp(L^{1/2})`). -/
def CZLog : Prop :=
  ∃ D : ℝ, ∀ L w : ℝ, 1 ≤ L → w ≤ Real.exp L → Rough.cZ w ≤ D * L

/-- (7) Theorem thm:weighted (the form of thm:cramer) at `F = d_C`, `δ = C` gives thm:divisor (the form of
thm:cramer) with the sharper exponent `C/2 − 1 + η` (the remark of line 134): `WPlan.DensityDC` gives
`Weighted.Density d_C C (2DC) x`, `WPlan.ExpDC` gives `Z ≤ e^{CD} L^C`. `B0` depends on `C` only, as in
`Weighted.DivCramBody` (which has `C(1/2 + η) − 1`). -/
def DivSharp : Prop :=
  Weighted.WCramBody →
  ∀ C : ℕ, 1 ≤ C → ∃ B0 : ℝ, ∀ (η : ℝ) (fa : ℕ) (ν : ℤ), 0 < η → η < 1 / 2 → 1 ≤ fa → ν ≠ 0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (f : ℕ → ℂ) (w : ℝ),
      Weighted.MultC f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ)) →
      Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (p : ℤ) + ν) -
          ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ ≤
        K * x * Real.log x ^ ((C : ℝ) / 2 - 1 + η)

end WCPlan
