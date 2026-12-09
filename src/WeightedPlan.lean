import WeightedDefs
import MobPlanDefs

/-!
# WeightedPlan: the required intermediates of WMob (Theorems thm:weighted and thm:divisor, the form of
Theorem thm:mobius; the paper lines 102-104, 123-134, 340-350)

Imports by name the frozen `WeightedDefs` (namespace `Weighted`; through it `TruncDefs`, `CramerDefs`, `MobDefs`,
`Cof2Defs`, `TypeIDefs` and the rest of the chain) and the frozen pack file `MobPlanDefs` (namespace `MobPlan`;
through it `AmpDefs`). Fresh namespace `WPlan`. Only closed propositions; NO new definition (so no pins Prop), no
proof. `L = log x`, `d_C = TypeI.tau C`, `F_T = Amp.F (bands) T`, `𝔉_T = TypeI.Fb X (sig f) (gamT f)`.

The statements follow the top-level audit's route, steps (0)-(10) of the stage goal.
* (1) `DCFacts` : `d_C(1) = 1`, `d_C` multiplicative, `d_C(p) = C`, `d_C(m) ≤ d_C(mn)` (`C ≥ 1`, `m, n ≥ 1`),
 `d_C(p_1 ⋯ p_k) = C^k` for distinct primes, and `d_C` (as a real function) is `Trunc.MultNN`.
* (2) `AmpW` : lem:amp for unbounded `f`: (a) `f(N) F_T(N) = 𝔉_T(N)` when no prime of a band of `T` divides `N`
 twice (multiplicativity only, `Weighted.MultC`); (b) `|f(N) F_T(N) − 𝔉_T(N)| ≤ (1 + C^{|T|}) d_C(N)` for every
 `N ≥ 1` when `|f| ≤ d_C` on the positive integers; (c) `|f ρ_T (h)| ≤ G(h)` for `h ≥ 1` whenever `|f| ≤ G` there.
 The parts (i), (iv), (v) of `MobPlan.AmpBridge` do not mention `f` and are used as they are.
* (3) `CoeffBounds` : `sig` reads its argument at primes only (so `ξ` may be replaced by `ξ 1_{prime}`, which
 `Trunc.Body1` needs at every natural `p`); `|ξψ(p)| ≤ B` when `|ξ| ≤ B`; `|γ_r(h)| ≤ d_C(h)` for `h ≥ 1` when
 `|γ| ≤ d_C` on the positive integers. (`MobPlan.FormsReduction` is an exact identity for arbitrary `ξ, γ, g`
 and is used unchanged.)
* (4) `MarkedTermW` : `MobPlan.MarkedTerm` with `Trunc.Body1` in place of `Cof.CofBody`: `|ξ(p)| ≤ C` at every
 natural `p`, `|γ(h)| ≤ d_C(h)` for `h ≥ 1`; the same scales, any accuracy `Asv > 0`, the sum over ALL `N` of
 `(A, B]`.
* (5) `TwiceDiv` : from `Trunc.DCMoment`: for `x^{1/2}/2 ≤ y ≤ x` the `n ∈ (y, 2y]` for which a prime of a band of
 `T` divides `a n + b` twice carry `∑ d_C(a n + b) ≪ y exp(−L^κ/3)` (Cauchy's inequality, the count of
 `MobPlan.AmpBridge` (iv), the second moment of `d_C` on a progression).
* (6) `UnmarkedW` : from `Trunc.BrunBody` and `Trunc.DCClass`: for every nonnegative multiplicative `F ≤ d_C` and
 every finite set `P` of primes, the three bounds of lem:brun (weights `1`, `Λ`, `Λ_w`) for `F 1_{(·, ∏P) = 1}`,
 with `exp(∑_{q ≤ x} F(q)/q − ∑_{q ≤ x, q ∈ P} F(q)/q)`; constants depending on `C, 𝔞, ν` only.
* (7) `DensityBands`, `DensityTotal` : the consequences of (eq:density): every band of the standard start has
 `∑ F(q)/q ≥ δ log c − E0`; for `|T'| ≤ K0`, `exp(−∑_{q ∈ bands ∉ T'} F(q)/q) ≤ D L^{−δγ_0 + E0(θ−κ)/log(8c)}`;
 and `exp(∑_{q ≤ x} F(q)/q) ≥ e^{−E0} (L / log 2)^δ`.
* (8) `DyadicW` : `MobPlan.DyadicSum` for terms bounded by `M` on `n ≤ x^{1/2}` (no bound elsewhere).
* (10) `DensityDC`, `ExpDC`, `DivSharp` : `Weighted.Density d_C C (2DC) x` for every `x` (from
 `TruncPlan.RecipAbs`); `exp(∑_{q ≤ x} d_C(q)/q) ≤ e^{CD} L^C`; and `Weighted.WMobBody` gives thm:divisor with
 the sharper exponent `C/2 − 1 + η` (the remark of line 134).

Roots (drafted, not statements here): `Weighted.MainWMob` from (1)-(8) and the reused `MobPlan.AmpBridge`,
`MobPlan.FormsReduction`, `MobPlan.BandProduct`, `MobPlan.MarkedSplit`; `Weighted.MainDMob` from `DivSharp`.
-/

namespace WPlan

open Finset

/-- (1) Facts on `d_C = TypeI.tau C`. -/
def DCFacts : Prop :=
  (∀ C : ℕ, TypeI.tau C 1 = 1) ∧
  (∀ C m n : ℕ, Nat.Coprime m n → TypeI.tau C (m * n) = TypeI.tau C m * TypeI.tau C n) ∧
  (∀ C p : ℕ, p.Prime → TypeI.tau C p = C) ∧
  (∀ C m n : ℕ, 1 ≤ C → 1 ≤ m → 1 ≤ n → TypeI.tau C m ≤ TypeI.tau C (m * n)) ∧
  (∀ (C : ℕ) (s : Finset ℕ), (∀ p ∈ s, p.Prime) → TypeI.tau C (∏ p ∈ s, p) = C ^ s.card) ∧
  (∀ C : ℕ, Trunc.MultNN (fun n : ℕ => (TypeI.tau C n : ℝ)))

/-- (2) lem:amp for unbounded `f`. (a) the identity of step 2 under multiplicativity only; (b) the difference
bound on every `N ≥ 1` when `|f| ≤ d_C` on the positive integers; (c) `|f ρ_T| ≤ G` on `h ≥ 1` when `|f| ≤ G`. -/
def AmpW : Prop :=
  (∀ x κ θ c : ℝ, 1 ≤ x → 1 ≤ c → ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data),
    1 ≤ T.card → MobPlan.TData x κ θ c T X → ∀ f : ℕ → ℂ, Weighted.MultC f → ∀ N : ℕ,
      Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T N →
      f N * ((Amp.F (MobPlan.bands x κ θ c) T N : ℚ) : ℂ) =
        TypeI.Fb X (EngineEnd.sig f) (MobPlan.gamT x κ θ c T f) N) ∧
  (∀ x κ θ c : ℝ, 1 ≤ x → 1 ≤ c → ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data),
    1 ≤ T.card → MobPlan.TData x κ θ c T X → ∀ (C : ℕ) (f : ℕ → ℂ), 1 ≤ C →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ)) → ∀ N : ℕ, 1 ≤ N →
      ‖f N * ((Amp.F (MobPlan.bands x κ θ c) T N : ℚ) : ℂ) -
          TypeI.Fb X (EngineEnd.sig f) (MobPlan.gamT x κ θ c T f) N‖ ≤
        (1 + (C : ℝ) ^ T.card) * (TypeI.tau C N : ℝ)) ∧
  (∀ (x κ θ c : ℝ) (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (f : ℕ → ℂ) (G : ℕ → ℝ),
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ G n) → ∀ h : ℕ, 1 ≤ h → ‖MobPlan.gamT x κ θ c T f h‖ ≤ G h)

/-- (3) The coefficients of the forms reduction obey the bounds of `Trunc.Body1`. (i) `sig` reads only primes,
so `ξ` may be replaced by `ξ 1_{prime}`; (ii) `|ξψ(p)| ≤ B` when `|ξ| ≤ B`; (iii) `|γ_r(h)| ≤ d_C(h)` for
`h ≥ 1` when `|γ| ≤ d_C` on the positive integers. -/
def CoeffBounds : Prop :=
  (∀ ξ : ℕ → ℂ, EngineEnd.sig (fun p : ℕ => if p.Prime then ξ p else 0) = EngineEnd.sig ξ) ∧
  (∀ (q : ℕ) (ψ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ) (B : ℝ), (∀ p : ℕ, ‖ξ p‖ ≤ B) →
    ∀ p : ℕ, ‖MobPlan.xiPsi ξ ψ p‖ ≤ B) ∧
  (∀ (C a1' a2 r : ℕ) (b2 : ℤ) (γ : ℕ → ℂ), 1 ≤ C →
    (∀ h : ℕ, 1 ≤ h → ‖γ h‖ ≤ (TypeI.tau C h : ℝ)) →
    ∀ h : ℕ, 1 ≤ h → ‖MobPlan.gamR a1' a2 b2 r γ h‖ ≤ (TypeI.tau C h : ℝ))

/-- (4) The marked term from `Trunc.Body1` (generalises `MobPlan.MarkedTerm`): for one `K0`-set `T`, the sum over
ALL `N ∈ (A, B]` of `g(N) 𝔉(fa N − ν)` with `|ξ(p)| ≤ C` at every natural `p` and `|γ(h)| ≤ d_C(h)` for
`h ≥ 1`, at the scale `A ∈ [x^{1/3}, D x]` of the shifted form, `|B − 2A| ≤ D`, bands of `L = log x` with
exponent `θ`, `Trunc.Body1` applied with `θ' > θ`. `K0` comes after `fa` (the order of `Trunc.Body1`). -/
def MarkedTermW : Prop :=
  Trunc.Body1 →
  ∀ (C : ℕ) (c κ θ θ' β Asv : ℝ) (fa : ℕ), 1 ≤ C → 2 ≤ c → 0 < κ → 0 < θ → θ < θ' →
    2 * θ' + 3 * κ < 1 → β < 1 - κ → 0 < Asv → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ (ν : ℤ) (D : ℕ), ν ≠ 0 → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ A B : ℤ, x ^ (1 / 3 : ℝ) ≤ (A : ℝ) → (A : ℝ) ≤ (D : ℝ) * x → B ≤ 2 * A + D → 2 * A ≤ B + D →
      ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data), T.card = K0 →
        MobPlan.TData x κ θ c T X →
      ∀ ξ γ g : ℕ → ℂ, (∀ p : ℕ, ‖ξ p‖ ≤ (C : ℝ)) → (∀ h : ℕ, 0 < h → ‖γ h‖ ≤ (TypeI.tau C h : ℝ)) →
        Mob.MultD g → (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ β) < (p : ℝ) → g p = -1) →
        ‖∑ N ∈ Finset.Ioc A B, Mob.atInt g N *
            TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * N - ν).toNat)‖ ≤
          K * (A : ℝ) * Real.log x ^ (-Asv)

open Classical in
/-- (5) Band primes dividing twice: for `x^{1/2}/2 ≤ y ≤ x`, the `n ∈ (⌊y⌋, ⌊2y⌋]` for which a prime of a band of
`T` divides `a n + b` twice carry `∑ d_C(a n + b) ≤ K y exp(−L^κ/3)`, uniformly in `T` and `y`. -/
def TwiceDiv : Prop :=
  Trunc.DCMoment →
  ∀ (C a : ℕ) (b : ℤ) (κ θ c : ℝ), 1 ≤ C → 1 ≤ a → 0 < κ → κ < 1 → θ < 1 → 1 ≤ c →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (y : ℝ),
      x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x → 0 ≤ (a : ℤ) * (⌊y⌋₊ : ℤ) + b →
      ∑ n ∈ (Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
          ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((a : ℤ) * (n : ℤ) + b).toNat)),
        (TypeI.tau C (((a : ℤ) * (n : ℤ) + b).toNat) : ℝ) ≤
      K * y * Real.exp (-(Real.log x ^ κ) / 3)

/-- (6) The unmarked bound: for every nonnegative multiplicative `F ≤ d_C` and every finite set `P` of primes, the
three bounds of lem:brun (weights `1`, `Λ`, `Λ_w`; the last two for `ν ≠ 0`) hold for `F 1_{(·, ∏P) = 1}` with
`exp(∑_{q ≤ x} F(q)/q − ∑_{q ≤ x, q ∈ P} F(q)/q)`, the constant depending on `C, 𝔞, ν` only. -/
def UnmarkedW : Prop :=
  Trunc.BrunBody → Trunc.DCClass →
  ∀ (C fa : ℕ) (ν : ℤ), 1 ≤ C → 1 ≤ fa →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (F : ℕ → ℝ) (P : Finset ℕ) (w : ℝ),
      Trunc.MultNN F → (∀ n : ℕ, 1 ≤ n → F n ≤ (TypeI.tau C n : ℝ)) → (∀ p ∈ P, p.Prime) →
      3 ≤ w → w ≤ x →
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
          Trunc.atR (fun m : ℕ => if Nat.Coprime m (∏ p ∈ P, p) then F m else 0)
            ((fa : ℤ) * (n : ℤ) + ν) ≤
        K * (x / Real.log x) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ) -
            ∑ q ∈ (Icc 1 ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ q ∈ P), F q / (q : ℝ))) ∧
      (ν ≠ 0 →
        (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ArithmeticFunction.vonMangoldt n *
            Trunc.atR (fun m : ℕ => if Nat.Coprime m (∏ p ∈ P, p) then F m else 0)
              ((fa : ℤ) * (n : ℤ) + ν) ≤
          K * (x / Real.log x) *
            Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ) -
              ∑ q ∈ (Icc 1 ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ q ∈ P), F q / (q : ℝ))) ∧
        (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, Cof2.Lw w n *
            Trunc.atR (fun m : ℕ => if Nat.Coprime m (∏ p ∈ P, p) then F m else 0)
              ((fa : ℤ) * (n : ℤ) + ν) ≤
          K * (x / Real.log x) *
            Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ) -
              ∑ q ∈ (Icc 1 ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ q ∈ P), F q / (q : ℝ))))

/-- (7) The density consequences for the bands of the standard start: for `x` large, (eq:density) up to `x`
gives `∑_{q ∈ P_i} F(q)/q ≥ δ log c − E0` for every band, and for every set `T'` of at most `K0` bands
`exp(−∑ F(q)/q) ≤ D L^{−δγ_0 + E0(θ−κ)/log(8c)}` over the primes of the bands outside `T'`, `D` depending on
`c, κ, θ, E0, K0` and the bound `Cd` for `δ` only. -/
def DensityBands : Prop :=
  ∀ (c κ θ E0 Cd : ℝ) (K0 : ℕ), 2 ≤ c → 0 < κ → κ < θ → θ ≤ 1 → 0 ≤ E0 →
    ∃ D x0 : ℝ, 0 < D ∧ ∀ x : ℝ, x0 ≤ x → ∀ (F : ℕ → ℝ) (δ : ℝ), (∀ n : ℕ, 0 ≤ F n) → 0 ≤ δ → δ ≤ Cd →
      Weighted.Density F δ E0 x →
      (∀ i : Fin (MobPlan.Nstar x κ θ c),
        δ * Real.log c - E0 ≤ ∑ q ∈ MobPlan.bands x κ θ c i, F q / (q : ℝ)) ∧
      ∀ T' : Finset (Fin (MobPlan.Nstar x κ θ c)), T'.card ≤ K0 →
        Real.exp (-(∑ q ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), F q / (q : ℝ))) ≤
          D * Real.log x ^ (-(δ * MobPlan.gam0 c κ θ) + E0 * (θ - κ) / Real.log (8 * c))

/-- (7) The lower bound from (eq:density) with `y = 2`, `y' = x`. -/
def DensityTotal : Prop :=
  ∀ (F : ℕ → ℝ) (δ E0 x : ℝ), (∀ n : ℕ, 0 ≤ F n) → 2 < x → Weighted.Density F δ E0 x →
    Real.exp (-E0) * (Real.log x / Real.log 2) ^ δ ≤
      Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ))

/-- (8) The dyadic step for unbounded terms (generalises `MobPlan.DyadicSum`): if `|t(n)| ≤ M` for
`1 ≤ n ≤ x^{1/2}` and every range `(y, 2y]` with `x^{1/2}/2 ≤ y ≤ x/2` carries at most `B y`, then the sum over
`1 ≤ n ≤ x` is at most `M x^{1/2} + B x`. -/
def DyadicW : Prop :=
  ∀ (t : ℕ → ℂ) (x B M : ℝ), 1 ≤ x → 0 ≤ M →
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (1 / 2 : ℝ) → ‖t n‖ ≤ M) →
    (∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → 2 * y ≤ x → ‖∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊, t n‖ ≤ B * y) →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, t n‖ ≤ M * x ^ (1 / 2 : ℝ) + B * x

/-- (10) (eq:density) for `F = d_C`, `δ = C`, `E0 = 2DC`, at every `x` (from `TruncPlan.RecipAbs`). -/
def DensityDC : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (C : ℕ) (x : ℝ), 1 ≤ C →
    Weighted.Density (fun n : ℕ => (TypeI.tau C n : ℝ)) (C : ℝ) (2 * D * C) x

/-- (10) `exp(∑_{q ≤ x} d_C(q)/q) ≤ e^{CD} L^C` for `x ≥ 2` (from `TruncPlan.RecipAbs`). -/
def ExpDC : Prop :=
  ∃ D : ℝ, ∀ (C : ℕ) (x : ℝ), 2 ≤ x →
    Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (TypeI.tau C q : ℝ) / (q : ℝ)) ≤
      Real.exp ((C : ℝ) * D) * Real.log x ^ (C : ℝ)

/-- (10) Theorem thm:weighted at `F = d_C`, `δ = C` gives thm:divisor with the sharper exponent `C/2 − 1 + η`
(the remark of line 134); `Weighted.DivMobBody` has `C(1/2 + η) − 1`. -/
def DivSharp : Prop :=
  Weighted.WMobBody →
  ∀ (C : ℕ) (η : ℝ) (a1 a2 : ℕ) (b1 b2 : ℤ), 1 ≤ C → 0 < η → η < 1 / 2 → 1 ≤ a1 → 1 ≤ a2 →
    (a1 : ℤ) * b2 ≠ (a2 : ℤ) * b1 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ f g : ℕ → ℂ,
      Weighted.MultC f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ)) → Mob.MultD g →
      (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - η)) < (p : ℝ) → g p = -1) →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)‖ ≤
        K * x * Real.log x ^ ((C : ℝ) / 2 - 1 + η)

end WPlan
