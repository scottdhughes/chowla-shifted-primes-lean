import OmModelDefs
import SqModelPlan

/-!
# OmModelPlan: DRAFT plan file of OmModel. Statements only, no proofs.

Interface specifications.

Imports the frozen `OmModelDefs` (namespace `OmModel`: `zOm`, `OmTwistBody`; through it the 41 chain files)
and the frozen pack file `SqModelPlan` (namespace `SqPlan`: `Gr`, `VrClosed`, `SmoothMoment`; through it
`WCramPlan`, `WeightedPlan`). Fresh namespace `OmPlan`. No definitions; closed propositions only.
`L = log x`, `ν = 2` throughout, `N = n + 2`, `M0 = Cof2Plan.M0 1 2 = 4`, `f0 = z^Ω ψ`,
`𝔉_T = TypeI.Fb X (sig z^Ω) (z^Ω ρ_T)`, `Λ_w = Cof2.Lw w`, `v_w = SqModel.vw 2 w`, `ε = L^{−θ}/2`,
`τ(m) = #divisors of m`, and for a finite set `BB` of primes `h_BB = ∏_{p ∣ h, p ∈ BB} p^{v_p(h)}`, `h' = h / h_BB`.
The filter "n odd" is written `Nat.Coprime n (Cof2Plan.M0 1 2)` and `N` as `((n : ℤ) + 2).toNat`, as in
`Cof2Plan.TI`, `Cof2Plan.MT` and `SqPlan`; the root converts with `OmModel.ShiftPin`.

EVERY constant of a statement below is chosen BEFORE `z` (uniformity on the unit circle).

Route steps and the order of the constants. A proof uses the statements named after `uses` through
`pg lean --uses`, in the order of its hypotheses.
* (C3a) `OmTwistConv`: the generic transfer of `OmModel.OmTwistBody` through a convolution `c ⋆ z^Ω ψ`.
 `A, θ, C0`; then `C, x0`; then `x, r, ψ, z, c, Y`. Uses nothing (adapt TwConv1432).
* (C3b) `OmConvSplit`: the summand `g` of (C3) is `c ⋆ z^Ω ψ` on `h ≥ 1`, with the moment of `c` bounded by the
 `BB`-smooth moment. `C1` (absolute) first; then `BB, D, r, ψ, u1, w, z`; then `c`; then `ε, Z`. No `x`.
 Uses nothing.
* (C3c) `SqPlan.SmoothMoment`: REUSED unchanged (SqModelPlan; proof SmMom1432.smooth_moment).
* (C3) `OmTwistTransfer`: `A, θ, Kb`; then `C, x0`; then `x, BB, D, r, ψ, u1, z, w, Y`.
 Uses (C3a), (C3b), (C3c) (adapt BTwGlue1432).
* (C4a) `SigBand`: `sig z^Ω (a_1 ⋯ a_K) = z^K` inside `TypeI.Fb` (disjoint bands). Exact, no constants.
 Uses nothing.
* (C4) `OmMarkedTwist`: the twisted marked sum for `T.card = K0`. `c, κ, θ, A, K0`; then `C, x0`; then
 `x, y, T, X, w, r, ψ, z`. Uses (C3), `SqPlan.VrClosed`, (C4a) (adapt SqMarked*1434).
* (C5) `OmMarkedModel`: the marked term for `T.card = K0`. `c, κ, θ, Asv, K0`; then `K, x0`; then
 `x, y, T, X, w, z`. Uses `SqPlan.VrClosed`, (C4), `MobPlan.AmpBridge` (adapt SqMarkedModel1437).
Roots (not in this file):
* `OmModel.MainOmTwist` : `--uses SqTwistPlan.PsiNonprincipal --uses SqTwistPlan.MeanFromLam`.
* `OmModel.MainMarkedCof` : `--uses WCPlan.MarkedTerm WCPlan.CZLog WPlan.DCFacts WPlan.AmpW WPlan.CoeffBounds
 WPlan.TwiceDiv MobPlan.AmpBridge MobPlan.BandProduct` (adapt WCMarkedBound1278 at `Asv = A + 1`).
* `OmModel.MainMarkedModel` : `--uses OmPlan.OmMarkedModel MobPlan.AmpBridge MobPlan.BandProduct
 SqModel.VwBounds OmModel.MainOmTwist OmModel.ZOmMultD OmModel.ShiftPin` (adapt SqMarkedRange1437).
-/

namespace OmPlan

open Finset

/-- (C3a) The generic transfer: for `A > 0`, `0 < θ < 1` and every `C0` there are `C, x0` such that for
`x ≥ x0`, every `ψ` modulo `r ≥ 1` with conductor `≠ 1`, every `|z| = 1`, every `c : ℕ → ℂ` and every
`Y ≥ x^{1/6}` with `∑_{d ≤ Y} |c(d)| d^{ε−1} ≤ C0 L^{C0}` (`ε = L^{−θ}/2`): `|∑_{h ≤ Y} (c ⋆ z^Ω ψ)(h)| ≤ C r Y L^{−A}`.
Proof (TwConv1432 with `b ψ` replaced by `z^Ω ψ` and `Sq.BTwistBody` by `OmTwistBody`):
`∑_{h ≤ Y} (c ⋆ f0)(h) = ∑_{d ≤ Y} c(d) ∑_{m ≤ Y/d} f0(m)`; `OmTwistBody` for `d ≤ Y^{1/2}` (`log(Y/d) ≥ L/12`),
the trivial bound and `(d/Y^{1/2})^ε ≥ 1` for `d > Y^{1/2}`. -/
def OmTwistConv : Prop :=
  OmModel.OmTwistBody →
  ∀ A : ℝ, 0 < A → ∀ θ C0 : ℝ, 0 < θ → θ < 1 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r → ψ.conductor ≠ 1 →
      ∀ z : ℂ, ‖z‖ = 1 →
      ∀ (c : ℕ → ℂ) (Y : ℝ), x ^ (1 / 6 : ℝ) ≤ Y →
        ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d‖ * (d : ℝ) ^ (Real.log x ^ (-θ) / 2 - 1) ≤ C0 * Real.log x ^ C0 →
        ‖∑ h ∈ Icc 1 ⌊Y⌋₊, ∑ d ∈ h.divisors, c d * (OmModel.zOm z (h / d) * ψ (h / d))‖ ≤
          C * (r : ℝ) * Y * Real.log x ^ (-A)

open Classical in
/-- (C3b) The convolution: there is `C1` such that for every finite set `BB`, divisor `D` of `M0 = 4`, character
`ψ` modulo `r ≥ 1`, `u1` with `|u1| ≤ 1`, real `w` and `|z| = 1` there is `c : ℕ → ℂ` with
`g(h) = ∑_{d ∣ h} c(d) z^{Ω(h/d)} ψ(h/d)` for every `h ≥ 1` (`g` the summand of (C3), the same text) and
`∑_{d ≤ Z} |c(d)| d^{ε−1} ≤ C1 ∑_{m ≤ Z, every prime factor of m in BB} τ(m) m^{ε−1}` for `0 ≤ ε ≤ 1/2`.
(`f0 = z^Ω ψ` is completely multiplicative, so `f0^{−1} = μ f0` and `c = g ⋆ μ f0 = f0 · (G ⋆ μ)` with
`g = f0 G`; `c(h) = c_BB(h_BB) c'(h')`, `|c_BB(m)| ≤ τ(m)`; `c'` multiplicative, supported on squarefree
integers coprime to `BB`, `c'(p) = z ψ(p)/(p−2)` at `p ≤ w`, `p ∉ BB`, `p ∤ M0 r`; `c'(p) = −z ψ(p)` at
`p ∣ D`, `p ∉ BB`; `c'(p) = 0` at every other prime; `C1 = 2 ∏_{p ≥ 3} (1 + p^{−1/2}/(p−2))` suffices.) -/
def OmConvSplit : Prop :=
  ∃ C1 : ℝ,
    ∀ BB : Finset ℕ, ∀ D : ℕ, D ∣ Cof2Plan.M0 1 2 →
    ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r →
    ∀ u1 : ℕ → ℂ, (∀ m : ℕ, ‖u1 m‖ ≤ 1) →
    ∀ (w : ℝ) (z : ℂ), ‖z‖ = 1 → ∃ c : ℕ → ℂ,
      (∀ h : ℕ, 1 ≤ h →
        (if ∀ p ∈ h.primeFactors, p ∉ BB → ¬ p ∣ D then
          OmModel.zOm z h * ψ h *
            u1 (∏ p ∈ h.primeFactors.filter (fun p : ℕ => p ∈ BB), p ^ h.factorization p) *
            (((∏ p ∈ h.primeFactors.filter
                (fun p : ℕ => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r),
                (((p : ℝ) - 1) / ((p : ℝ) - 2)) : ℝ)) : ℂ)
        else 0) =
          ∑ d ∈ h.divisors, c d * (OmModel.zOm z (h / d) * ψ (h / d))) ∧
      ∀ ε Z : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
        ∑ d ∈ Icc 1 ⌊Z⌋₊, ‖c d‖ * (d : ℝ) ^ (ε - 1) ≤
          C1 * ∑ m ∈ (Icc 1 ⌊Z⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB),
            (m.divisors.card : ℝ) * (m : ℝ) ^ (ε - 1)

open Classical in
/-- (C3) The transfer of `OmModel.OmTwistBody` to `g(h) = z^{Ω(h)} ψ(h) u1(h_BB) k(h') 1_{(h', D) = 1}`,
`h = h_BB h'`, `k(h') = ∏_{p ∣ h', p ≤ w, p ∤ M0 r} (p−1)/(p−2)`, `D ∣ M0 = 4`. For every `A` there are `C, x0`
with `|∑_{h ≤ Y} g(h)| ≤ C r Y L^{−A}` for `x ≥ x0`, `Y ≥ x^{1/6}`, every set `BB` of primes `≤ exp(L^θ)` with
`∑_{p ∈ BB} 1/p ≤ Kb log L`, every divisor `D` of `M0`, every `ψ` modulo `r ≥ 1` with conductor `≠ 1`, every
`|u1| ≤ 1`, every `|z| = 1` and every real `w`. `C, x0` after `A, θ, Kb`, before everything else. -/
def OmTwistTransfer : Prop :=
  OmModel.OmTwistBody →
  ∀ A : ℝ, 0 < A → ∀ θ Kb : ℝ, 0 < θ → θ < 1 → 0 ≤ Kb →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ BB : Finset ℕ, (∀ p ∈ BB, p.Prime ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ)) →
        ∑ p ∈ BB, (1 : ℝ) / (p : ℝ) ≤ Kb * Real.log (Real.log x) →
      ∀ D : ℕ, D ∣ Cof2Plan.M0 1 2 →
      ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r → ψ.conductor ≠ 1 →
      ∀ u1 : ℕ → ℂ, (∀ m : ℕ, ‖u1 m‖ ≤ 1) →
      ∀ z : ℂ, ‖z‖ = 1 →
      ∀ w Y : ℝ, x ^ (1 / 6 : ℝ) ≤ Y →
        ‖∑ h ∈ Icc 1 ⌊Y⌋₊,
            (if ∀ p ∈ h.primeFactors, p ∉ BB → ¬ p ∣ D then
              OmModel.zOm z h * ψ h *
                u1 (∏ p ∈ h.primeFactors.filter (fun p : ℕ => p ∈ BB), p ^ h.factorization p) *
                (((∏ p ∈ h.primeFactors.filter
                    (fun p : ℕ => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r),
                    (((p : ℝ) - 1) / ((p : ℝ) - 2)) : ℝ)) : ℂ)
            else 0)‖ ≤
          C * (r : ℝ) * Y * Real.log x ^ (-A)

/-- (C4a) The band coefficient of `𝔉_T` for `z^Ω`: if the bands of `X` are pairwise disjoint (their elements
are primes by `Dirty.P`), then `TypeI.Fb X (sig z^Ω) γ N = z^{X.K} ∑_a 1_{a ∣ N} γ(N/a)`, `a = a_1 ⋯ a_K`, one
prime from each band (`sig z^Ω (a) = z^{ω(a)}`, `ω(a) = X.K`). Every `z`, `γ`, `N`. -/
def SigBand : Prop :=
  ∀ (X : Dirty.Data), (∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j)) →
    ∀ (z : ℂ) (γ : ℕ → ℂ) (N : ℕ),
      TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) γ N =
        z ^ X.K * ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i},
          if TypeI.av a ∣ N then γ (N / TypeI.av a) else 0

/-- (C4) The twisted marked sum for `T.card = K0` bands on `(y, 2y]`, `x^{1/2}/2 ≤ y ≤ x`: for `2 ≤ r` with
`Pfr 1 2 w r` and `ψ` primitive modulo `r`, `|∑_{y<n≤2y, n odd} 𝔉_T(N) ψ(N) G_r(N)| ≤ C r y L^{−A}`,
every `A > 0`, every real `w`, every `|z| = 1`, no upper bound on `r`. `C, x0` after `c, κ, θ, A, K0`.
(`G_r(N) = G_r(1) k_r(N)`, `0 ≤ G_r(1) ≤ 1`; `N = a h`; (C3) for each `a` at both end points.) -/
def OmMarkedTwist : Prop :=
  Cof2Plan.PrimeBounds → OmModel.OmTwistBody →
  ∀ (c κ θ A : ℝ) (K0 : ℕ), 2 ≤ c → 0 < κ → κ < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ K0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data), T.card = K0 →
        MobPlan.TData x κ θ c T X →
      ∀ (w : ℝ) (r : ℕ) (ψ : DirichletCharacter ℂ r), 2 ≤ r → Cof2Plan.Pfr 1 2 w r → ψ.IsPrimitive →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
            TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                (((n : ℤ) + 2).toNat) *
              ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod r) *
              ((SqPlan.Gr 2 w r (((n : ℤ) + 2).toNat) : ℝ) : ℂ)‖ ≤
          C * (r : ℝ) * y * Real.log x ^ (-A)

/-- (C5) The marked term for `T.card = K0`, model weight, on `(y, 2y]`, `x^{1/2}/2 ≤ y ≤ x`,
`L ≤ w ≤ exp(L^{1/2})`, uniformly in `|z| = 1`:
`‖Sn X z^Ω (z^Ω ρ_T) 1 2 y Λ_w − ∑_{y<n≤2y, n odd} 𝔉_T(N) v_w(N)‖ ≤ K y L^{−Asv}`.
`K, x0` after `c, κ, θ, Asv, K0`; `θ' = (2θ + 1 − 3κ)/4` is internal. -/
def OmMarkedModel : Prop :=
  TypeI.TypeIBody → TypeI.ApBody → EngineAsm.VIn → Cof2Plan.T12TypeI → Cof2PlanB.ModelTypeI →
    Cof2Plan.PrimeBounds → OmModel.OmTwistBody →
  ∀ (c κ θ Asv : ℝ) (K0 : ℕ), 2 ≤ c → 0 < κ → κ < θ → 2 * θ + 3 * κ < 1 → 0 < Asv → 1 ≤ K0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data), T.card = K0 →
        MobPlan.TData x κ θ c T X →
      ∀ w : ℝ, Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖Cof2Plan.Sn X (OmModel.zOm z) (MobPlan.gamT x κ θ c T (OmModel.zOm z)) 1 2 y (Cof2.Lw w) -
            ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
              TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ((SqModel.vw 2 w (((n : ℤ) + 2).toNat) : ℝ) : ℂ)‖ ≤
          K * y * Real.log x ^ (-Asv)

end OmPlan
