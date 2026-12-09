import SqModelDefs
import WCramPlan

/-!
# SqModelPlan: the plan file of SqModel. Statements only, no proofs.

Imports the frozen `SqModelDefs` (namespace `SqModel`; through it the 38 chain files, among them `Cof2Plan`,
`Cof2PlanB`, `SqTwistDefs`, `WeightedDefs`, `TypeIDefs`, `RoughDefs`) and the frozen pack file `WCramPlan`
(namespace `WCPlan`; through it `WeightedPlan`, `MobPlanDefs`, `AmpDefs`). Fresh namespace `SqPlan`.
One definition (`Gr`), closed propositions. `L = log x`, `N = n + ν`, `M0 = Cof2Plan.M0 1 ν = 2|ν|`,
`b = Sq.b` (real) or `SqModel.bC` (complex), `v_w = SqModel.vw ν w`, `𝔉_T = TypeI.Fb X (sig b) (b ρ_T)`,
`Λ_w = Cof2.Lw w`, `ε = L^{−θ}/2`, `τ(m) = #divisors of m`, `f0 = b ψ`, and for a finite set `BB` of primes
`h_BB = ∏_{p ∣ h, p ∈ BB} p^{v_p(h)}` and `h' = h / h_BB`.

Route steps of the stage goal and the order in which the constants of each statement are chosen.
A proof of a statement uses the statements named after `uses` through `pg lean --uses`.
* (2) `VrClosed`: the closed form of `V_r` for the model weight (n32), with four pins of `Gr`.
 In (iii): `B1', ν`; then `x0`; then `x, y, w, r, N`. Uses nothing new (n32's proof).
* (3a) `TwistConv`: the generic transfer of `Sq.BTwistBody` through a convolution `c ⋆ f0`, for any `c` whose
 moment `∑_{d ≤ Y} |c(d)| d^{ε−1}` is at most `C0 L^{C0}`. `A, θ, C0`; then `C, x0`; then `x, r, ψ, c, Y`.
* (3b) `ConvSplit`: the summand `g` of (3) is `c ⋆ f0` on `h ≥ 1` for some `c`, and for `0 ≤ ε ≤ 1/2`
 `∑_{d ≤ Z} |c(d)| d^{ε−1} ≤ C1 ∑_{m ≤ Z, m composed of primes of BB} τ(m) m^{ε−1}`. `ν`; then `C1`; then
 `BB, D, r, ψ, u1, w`; then `c`; then `ε, Z`. Pure arithmetic (no `x`).
* (3c) `SmoothMoment`: `∑_{m ≤ Z, m composed of primes of BB} τ(m) m^{ε−1} ≤ C L^C` for every finite set `BB` of
 primes `≤ exp(L^θ)` with `∑_{BB} 1/p ≤ Kb log L`. `θ, Kb`; then `C, x0`; then `x, BB, Z`.
* (3) `BTwistTransfer`: the transfer of `Sq.BTwistBody` (n32), with ONE change against n32: the coprimality
 condition on the part of `h` outside `BB` is to a divisor `D` of `M0` (n32 has `D = M0`). With `D = M0` it
 covers `ν` even (the `h` that occur are odd); with `D = |ν|` it covers `ν` odd after the substitution `h = 2m`
 made in (4a) (n58). The `k`-product keeps `M0 * r` (NOT `D * r`: for odd `D` the prime `2` would enter with
 the factor `(2−1)/(2−2) = 0`). `A, θ, Kb, ν`; then `C, x0`; then `x, BB, D, r, ψ, u1, w, Y` (the constant
 depends on `ω(D) ≤ ω(M0)` only). Uses (3a), (3b), (3c): `C1` of (3b) at `ν`, `(C2, x2)` of (3c) at `(θ, Kb)`,
 then (3a) at `(A, θ, C0)` with `C0 = |C1| |C2| + |C2|`.
* (4a) `MarkedTwist`: the twisted marked sum `∑_{y<n≤2y, (n, M0) = 1} 𝔉_T(N) ψ(N) G_r(N)` for one band,
 `2 ≤ r` with `Pfr 1 ν w r`, `ψ` primitive modulo `r`: at most `C r y L^{−A}` (the key lemma of n58, S1-S11).
 `c, κ, θ, A, ν`; then `C, x0`; then `x, y, T, X, w, r, ψ`. Uses (3) at `(A + 5/2, θ, Kb = 1, ν)` and (2) (ii);
 inside: `u1(m) = ρ_T(m) κ_a(m)/U`, `U = ∏_{p ∈ BB} (p−1)/(p−2) ≤ L²`, `0 ≤ u1 ≤ 1` for every natural `m`.
* (4) `MarkedModel`: the marked term for one band. ORDER: `C3` (from `T12TypeI`) and the constants of
 `PrimeBounds` first; then `c, κ, θ, Asv, ν`; then (inside the proof) `θ' = (2θ + 1 − 3κ)/4`,
 `B1' = 3(|C3| + Asv + 2)`, `Cflat = 10 B1'`, `A4 = Asv + 2 B1' + 3/2` (the `A` of (4a); inside (4a) the `A` of
 (3) is `A4 + 5/2 = Asv + 2 B1' + 4`, n58's `A3`), the constants of `ModelTypeI` (iii) (at `A = Asv`), of
 `T12TypeI` (at `B1 = B1'`), of `VrClosed` (iii) (at `B1'`) and of `MarkedTwist` (at `A4`); then `K, x0`; then
 `x`, `y`, `T, X`, `w`. Uses (2) and (4a).
* (5) `MarkedRange`: the marked integers on one dyadic range. Order as in (4) (`w` after `x`, no `T`). Uses (4)
 at `Asv + 1`, `MobPlan.AmpBridge`, `MobPlan.BandProduct`, `SqModel.VwBounds`.
* (6, right) `UnmarkedModel`: the unmarked part of the model sum, absolutely, every real `w` (n44, audited by
 stage n50; unchanged in n65). `c, κ, θ, E0, ν`; then `K, x0`; then `x`, `y`, `w`. Uses `WPlan.UnmarkedW`,
 `WPlan.DensityBands`, `SqModel.VwFactor`.
The root is NOT in this file: a proof of `SqModel.MainSqModel` (node n46) from (5), (6, right),
`WCPlan.UnmarkedBound`, `WPlan.DyadicW`, `SqModel.VwBounds` through `--uses`, with `WRootW1234.parametersW`.
-/

namespace SqPlan

open Finset

/-- `G_r(N) = ∏_{p ≤ w, p ∤ M0 r N} (1 − 1/(p − 1))`, `M0 = Cof2Plan.M0 1 ν = 2|ν|` (n32). -/
noncomputable def Gr (ν : ℤ) (w : ℝ) (r N : ℕ) : ℝ :=
  ∏ p ∈ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r * N), (1 - 1 / ((p : ℝ) - 1))

open Classical in
/-- (2) The closed form of `V_r` for the model weight at the scale `y` (`Q = ⌊y^{9/20}⌋`, `E = y^{1/100}`):
(i) `c(w) G_1(N) = v_w(N)`; (ii) `G_r(N) = G_r(1) ∏_{p ∣ N, p ≤ w, p ∤ M0 r} (p−1)/(p−2)` for `N ≥ 1`;
(iii) `V_r(N) = 1_{Pfr r, (r,N)=1} c(w) μ(r)/φ(r) G_r(N) + O(exp(−L^{1/2}/300))` uniformly in
`1 ≤ r ≤ (log y)^{B1'}`, `N`, `3 ≤ w ≤ exp(L^{1/2})`, `x^{1/2}/2 ≤ y ≤ x`; (iv) pins of `Gr`:
`G_1(1) = 3/8`, `G_3(1) = 3/4`, `G_1(15) = 1` at `ν = 1`, `w = 5`, and `G_1(1) = 3/4` at `ν = 3`, `w = 5`. -/
def VrClosed : Prop :=
  (∀ (ν : ℤ) (w : ℝ) (N : ℕ), Rough.cZ w * Gr ν w 1 N = SqModel.vw ν w N) ∧
  (∀ (ν : ℤ) (w : ℝ) (r N : ℕ), 1 ≤ N →
    Gr ν w r N = Gr ν w r 1 *
      ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))) ∧
  (Cof2Plan.PrimeBounds →
    ∀ (B1' : ℝ) (ν : ℤ), ν ≠ 0 → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ w : ℝ, 3 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ∀ r N : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log y ^ B1' →
        ‖TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊ (fun e => ((Cof2Plan.Wmod y 1 ν w e : ℝ) : ℂ)) r N -
            (((if Cof2Plan.Pfr 1 ν w r ∧ Nat.Coprime r N then
                Rough.cZ w * Cof2Plan.mu r / (r.totient : ℝ) * Gr ν w r N else 0 : ℝ)) : ℂ)‖ ≤
          Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300)) ∧
  (Gr 1 5 1 1 = 3 / 8 ∧ Gr 1 5 3 1 = 3 / 4 ∧ Gr 1 5 1 15 = 1 ∧ Gr 3 5 1 1 = 3 / 4)

/-- (3a) The generic transfer: for `A > 0`, `0 < θ < 1` and every `C0` there are `C, x0` such that for
`x ≥ x0`, every admissible `ψ` modulo `r ≥ 1`, every `c : ℕ → ℂ` and every `Y ≥ x^{1/6}` with
`∑_{d ≤ Y} |c(d)| d^{ε−1} ≤ C0 L^{C0}` (`ε = L^{−θ}/2`): `|∑_{h ≤ Y} (c ⋆ bψ)(h)| ≤ C r Y L^{−A}`.
Proof: `∑_{h ≤ Y} (c ⋆ bψ)(h) = ∑_{d ≤ Y} c(d) ∑_{m ≤ Y/d} b(m) ψ(m)`; `Sq.BTwistBody` for `d ≤ Y^{1/2}`
(`log(Y/d) ≥ L/12`), the trivial bound and `(d/Y^{1/2})^ε ≥ 1` for `d > Y^{1/2}` (`Y^{−ε/2} ≤ exp(−L^{1−θ}/24)`). -/
def TwistConv : Prop :=
  Sq.BTwistBody →
  ∀ A : ℝ, 0 < A → ∀ θ C0 : ℝ, 0 < θ → θ < 1 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r → Sq.Admissible ψ →
      ∀ (c : ℕ → ℂ) (Y : ℝ), x ^ (1 / 6 : ℝ) ≤ Y →
        ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d‖ * (d : ℝ) ^ (Real.log x ^ (-θ) / 2 - 1) ≤ C0 * Real.log x ^ C0 →
        ‖∑ h ∈ Icc 1 ⌊Y⌋₊, ∑ d ∈ h.divisors, c d * (((Sq.b (h / d) : ℝ) : ℂ) * ψ (h / d))‖ ≤
          C * (r : ℝ) * Y * Real.log x ^ (-A)

open Classical in
/-- (3b) The convolution: for `ν ≠ 0` there is `C1` such that for every finite set `BB`, divisor `D` of `M0`,
character `ψ` modulo `r ≥ 1`, `u1` with `|u1| ≤ 1` and real `w` there is `c : ℕ → ℂ` with
`g(h) = ∑_{d ∣ h} c(d) b(h/d) ψ(h/d)` for every `h ≥ 1` (`g` the summand of (3), the same text) and
`∑_{d ≤ Z} |c(d)| d^{ε−1} ≤ C1 ∑_{m ≤ Z, every prime factor of m in BB} τ(m) m^{ε−1}` for `0 ≤ ε ≤ 1/2`.
(`c = g ⋆ f0^{−1}`; `c(h) = c_BB(h_BB) c'(h')`, `|c_BB(m)| ≤ τ(m)`; `c'` multiplicative, `c'(p) = ψ(p)/(p−2)`
(`p ≡ 1 (4)`), `c'(p²) = ψ(p)²/(p−2)` (`p ≡ 3 (4)`) at `p ≤ w`, `p ∉ BB`, `p ∤ M0 r`; `|c'(p^j)| ≤ 1`, `j ≤ 2`, at
`p ∣ D`; trivial elsewhere; `C1 = 2^{ω(M0)} exp(3 ∑_p p^{−3/2})` suffices.) -/
def ConvSplit : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∃ C1 : ℝ,
    ∀ BB : Finset ℕ, ∀ D : ℕ, D ∣ Cof2Plan.M0 1 ν →
    ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r →
    ∀ u1 : ℕ → ℂ, (∀ m : ℕ, ‖u1 m‖ ≤ 1) →
    ∀ w : ℝ, ∃ c : ℕ → ℂ,
      (∀ h : ℕ, 1 ≤ h →
        (if ∀ p ∈ h.primeFactors, p ∉ BB → ¬ p ∣ D then
          ((Sq.b h : ℝ) : ℂ) * ψ h *
            u1 (∏ p ∈ h.primeFactors.filter (fun p : ℕ => p ∈ BB), p ^ h.factorization p) *
            (((∏ p ∈ h.primeFactors.filter
                (fun p : ℕ => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r),
                (((p : ℝ) - 1) / ((p : ℝ) - 2)) : ℝ)) : ℂ)
        else 0) =
          ∑ d ∈ h.divisors, c d * (((Sq.b (h / d) : ℝ) : ℂ) * ψ (h / d))) ∧
      ∀ ε Z : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
        ∑ d ∈ Icc 1 ⌊Z⌋₊, ‖c d‖ * (d : ℝ) ^ (ε - 1) ≤
          C1 * ∑ m ∈ (Icc 1 ⌊Z⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB),
            (m.divisors.card : ℝ) * (m : ℝ) ^ (ε - 1)

/-- (3c) The moment over the integers composed of primes of `BB`: for `θ > 0`, `Kb ≥ 0` there are `C, x0`
with `∑_{m ≤ Z, every prime factor of m in BB} τ(m) m^{ε−1} ≤ C L^C` (`ε = L^{−θ}/2`) for `x ≥ x0`, every
finite set `BB` of primes `≤ exp(L^θ)` with `∑_{p ∈ BB} 1/p ≤ Kb log L`, and every `Z`.
(`≤ ∏_{p ∈ BB} (1 − p^{ε−1})^{−2}`, `p^ε ≤ e^{1/2}` on `BB`.) -/
def SmoothMoment : Prop :=
  ∀ θ Kb : ℝ, 0 < θ → 0 ≤ Kb →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ BB : Finset ℕ, (∀ p ∈ BB, p.Prime ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ)) →
        ∑ p ∈ BB, (1 : ℝ) / (p : ℝ) ≤ Kb * Real.log (Real.log x) →
      ∀ Z : ℝ,
        ∑ m ∈ (Icc 1 ⌊Z⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB),
            (m.divisors.card : ℝ) * (m : ℝ) ^ (Real.log x ^ (-θ) / 2 - 1) ≤
          C * Real.log x ^ C

open Classical in
/-- (3) The transfer of `Sq.BTwistBody` to `g(h) = b(h) ψ(h) u1(h_BB) k(h') 1_{(h', D) = 1}`, `h = h_BB h'`
(`h_BB` the part of `h` on the primes of `BB`), `k(h') = ∏_{p ∣ h', p ≤ w, p ∤ M0 r} (p−1)/(p−2)`, `D ∣ M0`.
For every `A` there is `C` with `|∑_{h ≤ Y} g(h)| ≤ C r Y L^{−A}` for `Y ≥ x^{1/6}`, every admissible `ψ` modulo
`r`, every set `BB` of primes `≤ exp(L^θ)` with `∑_{p ∈ BB} 1/p ≤ Kb log L`, every divisor `D` of `M0`, every
`|u1| ≤ 1` and every `w`. `C, x0` after `A, θ, Kb, ν`. -/
def BTwistTransfer : Prop :=
  Sq.BTwistBody →
  ∀ A : ℝ, 0 < A → ∀ θ Kb : ℝ, 0 < θ → θ < 1 → 0 ≤ Kb → ∀ ν : ℤ, ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ BB : Finset ℕ, (∀ p ∈ BB, p.Prime ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ)) →
        ∑ p ∈ BB, (1 : ℝ) / (p : ℝ) ≤ Kb * Real.log (Real.log x) →
      ∀ D : ℕ, D ∣ Cof2Plan.M0 1 ν →
      ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r → Sq.Admissible ψ →
      ∀ u1 : ℕ → ℂ, (∀ m : ℕ, ‖u1 m‖ ≤ 1) →
      ∀ w Y : ℝ, x ^ (1 / 6 : ℝ) ≤ Y →
        ‖∑ h ∈ Icc 1 ⌊Y⌋₊,
            (if ∀ p ∈ h.primeFactors, p ∉ BB → ¬ p ∣ D then
              ((Sq.b h : ℝ) : ℂ) * ψ h *
                u1 (∏ p ∈ h.primeFactors.filter (fun p : ℕ => p ∈ BB), p ^ h.factorization p) *
                (((∏ p ∈ h.primeFactors.filter
                    (fun p : ℕ => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r),
                    (((p : ℝ) - 1) / ((p : ℝ) - 2)) : ℝ)) : ℂ)
            else 0)‖ ≤
          C * (r : ℝ) * Y * Real.log x ^ (-A)

/-- (4a) The twisted marked sum for one band `T = {i}` on `(y, 2y]`, `x^{1/2}/2 ≤ y ≤ x`: for `2 ≤ r` with
`Pfr 1 ν w r` and `ψ` primitive modulo `r`, `|∑_{y<n≤2y, (n, M0) = 1} 𝔉_T(N) ψ(N) G_r(N)| ≤ C r y L^{−A}`,
every `A > 0`, every real `w`, no upper bound on `r` (n58, key lemma S1-S11, with `G_r(N) = G_r(1) k_r(N)` and
`0 ≤ G_r(1) ≤ 1`). -/
def MarkedTwist : Prop :=
  Cof2Plan.PrimeBounds → Sq.BTwistBody →
  ∀ (c κ θ A : ℝ) (ν : ℤ), 2 ≤ c → 0 < κ → κ < θ → 2 * θ + 3 * κ < 1 → 0 < A → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data), T.card = 1 →
        MobPlan.TData x κ θ c T X →
      ∀ (w : ℝ) (r : ℕ) (ψ : DirichletCharacter ℂ r), 2 ≤ r → Cof2Plan.Pfr 1 ν w r → ψ.IsPrimitive →
        ‖∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
            TypeI.Fb X (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
                (((n : ℤ) + ν).toNat) *
              ψ ((((n : ℤ) + ν).toNat : ℕ) : ZMod r) *
              ((Gr ν w r (((n : ℤ) + ν).toNat) : ℝ) : ℂ)‖ ≤
          C * (r : ℝ) * y * Real.log x ^ (-A)

/-- (4) The marked term for one band `T = {i}`, model weight, on `(y, 2y]`, `x^{1/2}/2 ≤ y ≤ x`,
`L ≤ w ≤ exp(L^{1/2})`: `‖Sn X b (b ρ_T) 1 ν y Λ_w − ∑_{y<n≤2y, (n, M0) = 1} 𝔉_T(N) v_w(N)‖ ≤ K y L^{−Asv}`.
The proof uses (2) and (4a) through `--uses`; `θ' = (2θ + 1 − 3κ)/4` is internal. -/
def MarkedModel : Prop :=
  TypeI.TypeIBody → TypeI.ApBody → EngineAsm.VIn → Cof2Plan.T12TypeI → Cof2PlanB.ModelTypeI →
    Cof2Plan.PrimeBounds → Sq.BTwistBody →
  ∀ (c κ θ Asv : ℝ) (ν : ℤ), 2 ≤ c → 0 < κ → κ < θ → 2 * θ + 3 * κ < 1 → 0 < Asv → ν ≠ 0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data), T.card = 1 →
        MobPlan.TData x κ θ c T X →
      ∀ w : ℝ, Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖Cof2Plan.Sn X SqModel.bC (MobPlan.gamT x κ θ c T SqModel.bC) 1 ν y (Cof2.Lw w) -
            ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
              TypeI.Fb X (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
                  (((n : ℤ) + ν).toNat) *
                ((SqModel.vw ν w (((n : ℤ) + ν).toNat) : ℝ) : ℂ)‖ ≤
          K * y * Real.log x ^ (-Asv)

/-- (5) The integers with at least one marked band, on one dyadic range, model against `Λ_w`. -/
def MarkedRange : Prop :=
  TypeI.TypeIBody → TypeI.ApBody → EngineAsm.VIn → Cof2Plan.T12TypeI → Cof2PlanB.ModelTypeI →
    Cof2Plan.PrimeBounds → Mob.VThree → Sq.BTwistBody →
  ∀ (c κ θ Asv : ℝ) (ν : ℤ), 2 ≤ c → 0 < κ → κ < θ → 2 * θ + 3 * κ < 1 → 0 < Asv → ν ≠ 0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ w : ℝ, Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
            (if 1 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat) then
              ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν) else 0) -
          ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
            (if 1 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat) then
              Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν) else 0)‖ ≤
          K * y * Real.log x ^ (-Asv)

/-- (6, right) The unmarked part of the model sum, absolutely, every real `w` (n44). -/
def UnmarkedModel : Prop :=
  Trunc.BrunBody → Trunc.DCClass → Sq.BSumBody →
  ∀ (c κ θ E0 : ℝ) (ν : ℤ), 2 ≤ c → 0 < κ → κ < θ → θ < 1 → 0 ≤ E0 → ν ≠ 0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → Weighted.Density Sq.b (1 / 2) E0 x →
      ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x → ∀ w : ℝ,
        ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
            Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat) < 1),
          ‖Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν)‖ ≤
        K * y * Real.log x ^
          (-(1 / 2 : ℝ) - 1 / 2 * MobPlan.gam0 c κ θ + E0 * (θ - κ) / Real.log (8 * c))

end SqPlan
