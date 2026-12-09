import MobPlanDefs

/-!
# MobPlan: the required intermediates and the decompositions of the two targets of Mobius

the paper (sha256 f178a5fbc47e5ee2...), sec:amp, lines 208-292. Imports the frozen `MobPlanDefs` by name
(through it `MobDefs`, `AmpDefs` and the chain). Only closed propositions; no proofs. `L = log x`.

* `AmpBridge` : Lemma lem:amp (i)-(iii) for the bands of this stage (from `Amp.PartI`-`III`), step 2 of the
 top-level audit (`f(N) F_T(N) = 𝔉_T(N)` with `ξ = f` on band primes and `γ = f ρ_T`, when no prime of a band of `T`
 divides `N` twice; `|𝔉_T| ≤ 1` always), the count of the other `n`, and the band facts the other pieces use.
* `FormsReduction` : step 3 (lines 256-267), the exact identity between the sum over `n` and a combination of
 bilinear forms in `N1 = a1 n + b1`, with `Δ`, `a1'`, `a2'` and the detection of `N2 ≡ b2 (a2)` by the
 characters modulo `a2`; total coefficient mass at most `a2`.
* `MarkedTerm` : `Cof.CofBody` applied at the scale `A` of the shifted form (`x^{1/3} ≤ A ≤ D x`, interval
 `(A, B]` with `|B - 2A| ≤ D`) to the bands of `T` built with `L = log x`, using `θ' > θ` (step 0, scales).
* `SieveOne`, `SieveTwo` : step 4 and the `S3` sieve, as explicit finite inequalities: Selberg's sieve with
 Rankin's lower bound for the bounding sum (`log D ≥ 4 ∑ r log p / p`) and the remainder summed.
* `BandProduct` : the products `∏ (1 - 1/p)`, `∏ (1 - 2/p)` over the bands outside a bounded set, from `VThree`;
 the weighted sum `∑ log p / p` over the band primes; the count `N_*`.
* `DyadicSum` : step 5 (line 250): `n ≤ x^{1/2}` trivially, the rest in ranges `(y, 2y]`.
* `MarkedSplit` : the marked-band combinatorics of lines 275 and 280-283 (the signed expansion of
 `1_{ϖ(N) < K}` in `1_{(N, Π_W) = 1}`, the covering by `T'`, the numbers of sets) and `g_W`.
* `RootMob`, `RootChowla` : the intermediates imply `Mob.Main` and `Mob.MainChowla`.
-/

namespace MobPlan

open Finset

open Classical in
/-- Lemma lem:amp for the bands of this stage, step 2, and the band facts.
(i) lem:amp (i). (ii) lem:amp (ii) with step 2: `f(N) F_T(N) = 𝔉_T(N)` if no prime of a band of `T` divides `N`
twice. (iii) lem:amp (iii): `|𝔉_T(N)| ≤ 1` for every `N`; also `F_T ∈ {0, 1}` and `|f ρ_T| ≤ 1`.
(iv) the `n ∈ (Y1, Y2]` for which a prime of a band of `T` divides `a n + b` twice number at most
`2 (Y2 - Y1) exp(-L^κ) + exp(L^θ)`. (v) the band primes lie in `(exp(L^κ), exp(L^θ)]`; the bands are disjoint
sets of primes; every `T` is carried by some `X`, and the bands of such an `X` are disjoint subsets of
`bandPrimes T`. -/
def AmpBridge : Prop :=
  (∀ x κ θ c : ℝ, 1 ≤ x → 1 ≤ c → ∀ K : ℕ, 1 ≤ K → ∀ n : ℕ,
    (if K ≤ Amp.varpi (bands x κ θ c) n then (1 : ℚ) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin (Nstar x κ θ c))).powersetCard K, Amp.F (bands x κ θ c) T n) ∧
  (∀ x κ θ c : ℝ, 1 ≤ x → 1 ≤ c → ∀ (T : Finset (Fin (Nstar x κ θ c))) (X : Dirty.Data), 1 ≤ T.card →
    TData x κ θ c T X → ∀ f : ℕ → ℂ, Mob.MultD f → ∀ N : ℕ, Amp.NoSelectedSquare (bands x κ θ c) T N →
      f N * ((Amp.F (bands x κ θ c) T N : ℚ) : ℂ) = TypeI.Fb X (EngineEnd.sig f) (gamT x κ θ c T f) N) ∧
  (∀ x κ θ c : ℝ, 1 ≤ x → 1 ≤ c → ∀ (T : Finset (Fin (Nstar x κ θ c))) (X : Dirty.Data), 1 ≤ T.card →
    TData x κ θ c T X → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      (∀ N : ℕ, ‖TypeI.Fb X (EngineEnd.sig f) (gamT x κ θ c T f) N‖ ≤ 1) ∧
      (∀ N : ℕ, Amp.F (bands x κ θ c) T N = 0 ∨ Amp.F (bands x κ θ c) T N = 1) ∧
      (∀ h : ℕ, ‖gamT x κ θ c T f h‖ ≤ 1)) ∧
  (∀ (a : ℕ) (b : ℤ) (κ θ c : ℝ), 1 ≤ a → 0 < κ → 1 ≤ c → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ (T : Finset (Fin (Nstar x κ θ c))) (Y1 Y2 : ℕ), 0 ≤ (a : ℤ) * (Y1 : ℤ) + b →
      (((Finset.Ioc Y1 Y2).filter (fun n : ℕ =>
          ¬ Amp.NoSelectedSquare (bands x κ θ c) T (((a : ℤ) * (n : ℤ) + b).toNat))).card : ℝ) ≤
        2 * ((Y2 - Y1 : ℕ) : ℝ) * Real.exp (-(Real.log x ^ κ)) + Real.exp (Real.log x ^ θ)) ∧
  (∀ x κ θ c : ℝ, 1 < x → 0 < κ → 1 ≤ c →
    (∀ (W : Finset (Fin (Nstar x κ θ c))) (p : ℕ), p ∈ bandPrimes x κ θ c W →
      p.Prime ∧ Real.exp (Real.log x ^ κ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ)) ∧
    Amp.PrimeBands (bands x κ θ c) ∧ Amp.DisjointBands (bands x κ θ c) ∧
    ∀ T : Finset (Fin (Nstar x κ θ c)), (∃ X : Dirty.Data, TData x κ θ c T X) ∧
      ∀ X : Dirty.Data, TData x κ θ c T X →
        X.K = T.card ∧ (∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j)) ∧
          ∀ i : Fin X.K, Dirty.P X i ⊆ bandPrimes x κ θ c T)

/-- Step 3 (lines 256-267), exact. For `n ∈ (Y1, Y2]`, `N1 = a1 n + b1`, `N2 = a2 n + b2`, the sum of
`g(N1) 𝔉(N2)` equals `∑_{r ∈ (ℤ/a2)^*} ∑_{ψ mod a2} φ(a2)^{-1} ψ̄(r)` times the sum over ALL integers
`N1 ∈ (a1 Y1 + b1, a1 Y2 + b1]` of `g(N1) 𝔉_{r,ψ}(a2' N1 - Δ)`, where `𝔉_{r,ψ}` has `ξψ` on `A_T` and
`γ_r(h) = 1_{a1' ∣ h} γ(h/a1') 1_{r h/a1' ≡ b2 (a2)}` on the cofactor. Hypotheses: the bands of `X` are
disjoint and none of their primes divides `a2`; `a2 Y1 + b2 ≥ 0` (so every argument is positive). The total
coefficient mass is at most `a2`. -/
def FormsReduction : Prop :=
  ∀ (a1 a2 : ℕ) (b1 b2 : ℤ), 1 ≤ a1 → 1 ≤ a2 →
    (∑ r ∈ (Finset.range a2).filter (fun r : ℕ => Nat.Coprime r a2), ∑ ψ : DirichletCharacter ℂ a2,
        ‖((Nat.totient a2 : ℂ))⁻¹ * (starRingEnd ℂ) (ψ (r : ZMod a2))‖ ≤ (a2 : ℝ)) ∧
    ∀ X : Dirty.Data, (∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j)) →
      (∀ i : Fin X.K, ∀ p ∈ Dirty.P X i, ¬ p ∣ a2) →
      ∀ (ξ γ g : ℕ → ℂ) (Y1 Y2 : ℕ), 0 ≤ (a2 : ℤ) * (Y1 : ℤ) + b2 →
        ∑ n ∈ Finset.Ioc Y1 Y2, Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) *
            TypeI.Fb X (EngineEnd.sig ξ) γ (((a2 : ℤ) * (n : ℤ) + b2).toNat) =
          ∑ r ∈ (Finset.range a2).filter (fun r : ℕ => Nat.Coprime r a2), ∑ ψ : DirichletCharacter ℂ a2,
            ((Nat.totient a2 : ℂ))⁻¹ * (starRingEnd ℂ) (ψ (r : ZMod a2)) *
              ∑ N1 ∈ Finset.Ioc ((a1 : ℤ) * (Y1 : ℤ) + b1) ((a1 : ℤ) * (Y2 : ℤ) + b1),
                Mob.atInt g N1 *
                  TypeI.Fb X (EngineEnd.sig (xiPsi ξ ψ)) (gamR (dil a1 a2) a2 b2 r γ)
                    (((dil a2 a1 : ℤ) * N1 - Delta a1 a2 b1 b2).toNat)

/-- The bound for one `K0`-set `T` from `Cof.CofBody` (step 3, lines 264-267), with the scale remark of step 0.
The bands are those of `L = log x` with exponent `θ`; `Cof.CofBody` is applied with `θ' > θ` at the scale
`A ∈ [x^{1/3}, D x]` of the shifted form, with dilation `fa` and shift `-ν`. `K0` is taken after `fa` (the order
of `Cof.CofBody`). `g` is multiplicative with `g(p) = -1` above `exp(L^β)`, `β < 1 - κ`. -/
def MarkedTerm : Prop :=
  Cof.CofBody →
  ∀ (c κ θ θ' β Asv : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → θ < θ' → 2 * θ' + 3 * κ < 1 → β < 1 - κ →
    0 < Asv → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ (ν : ℤ) (D : ℕ), ν ≠ 0 → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ A B : ℤ, x ^ (1 / 3 : ℝ) ≤ (A : ℝ) → (A : ℝ) ≤ (D : ℝ) * x → B ≤ 2 * A + D → 2 * A ≤ B + D →
      ∀ (T : Finset (Fin (Nstar x κ θ c))) (X : Dirty.Data), T.card = K0 → TData x κ θ c T X →
      ∀ ξ γ g : ℕ → ℂ, (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → Mob.MultD g →
        (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ β) < (p : ℝ) → g p = -1) →
        ‖∑ N ∈ Finset.Ioc A B, Mob.atInt g N * TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * N - ν).toNat)‖ ≤
          C * (A : ℝ) * Real.log x ^ (-Asv)

/-- Step 4 (line 275), one residue class: Selberg's upper-bound sieve with Rankin's lower bound for the
bounding sum, the remainder summed. For a finite set `S` of primes not dividing `a` and `D ≥ 1` with
`4 ∑_{p ∈ S} log p / p ≤ log D`, the `n ∈ (Y1, Y2]` with `a n + b` coprime to every `p ∈ S` number at most
`2 (Y2 - Y1) ∏_{p ∈ S} (1 - 1/p) + D (1 + log D)^3`. -/
def SieveOne : Prop :=
  ∀ (S : Finset ℕ) (a : ℕ) (b : ℤ) (Y1 Y2 : ℕ) (D : ℝ),
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ a) → 1 ≤ D → 4 * ∑ p ∈ S, Real.log p / p ≤ Real.log D →
      (((Finset.Ioc Y1 Y2).filter (fun n : ℕ => ∀ p ∈ S, ¬ (p : ℤ) ∣ (a : ℤ) * (n : ℤ) + b)).card : ℝ) ≤
        2 * ((Y2 - Y1 : ℕ) : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ)) + D * (1 + Real.log D) ^ 3

/-- The sieve for `S3` (line 291), two residue classes modulo each sifting prime: for a finite set `S` of primes
`p > 2` not dividing `a1 a2 (a1 b2 - a2 b1)` and `D ≥ 1` with `8 ∑_{p ∈ S} log p / p ≤ log D`, the
`n ∈ (Y1, Y2]` with both `a1 n + b1` and `a2 n + b2` coprime to every `p ∈ S` number at most
`2 (Y2 - Y1) ∏_{p ∈ S} (1 - 2/p) + D (1 + log D)^6`. -/
def SieveTwo : Prop :=
  ∀ (S : Finset ℕ) (a1 a2 : ℕ) (b1 b2 : ℤ) (Y1 Y2 : ℕ) (D : ℝ),
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ (a1 : ℤ) * (a2 : ℤ) * ((a1 : ℤ) * b2 - (a2 : ℤ) * b1)) → 1 ≤ D →
      8 * ∑ p ∈ S, Real.log p / p ≤ Real.log D →
      (((Finset.Ioc Y1 Y2).filter (fun n : ℕ => ∀ p ∈ S,
          ¬ (p : ℤ) ∣ (a1 : ℤ) * (n : ℤ) + b1 ∧ ¬ (p : ℤ) ∣ (a2 : ℤ) * (n : ℤ) + b2)).card : ℝ) ≤
        2 * ((Y2 - Y1 : ℕ) : ℝ) * ∏ p ∈ S, (1 - 2 / (p : ℝ)) + D * (1 + Real.log D) ^ 6

/-- The product over the bands (line 275), from `VThree`: for every bounded `K` and `ε > 0`, for large `x`
and every set `T'` of at most `K` bands, `∏ (1 - 1/p) ≪ L^{-γ0 + ε}` and `∏ (1 - 2/p) ≪ L^{-2γ0 + ε}` over the
primes of the bands outside `T'`; `∑ log p / p ≪ L^θ` over all band primes; `(N_* + 1)^K ≤ L^ε`; and
`|N_* - (θ - κ) log L / log(8c)| ≤ 1`. -/
def BandProduct : Prop :=
  Mob.VThree →
  ∀ c κ θ : ℝ, 2 ≤ c → 0 < κ → κ < θ → ∀ (K : ℕ) (ε : ℝ), 0 < ε →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      (∀ T' : Finset (Fin (Nstar x κ θ c)), T'.card ≤ K →
        ∏ p ∈ bandPrimes x κ θ c (Finset.univ \ T'), (1 - 1 / (p : ℝ)) ≤
            C * Real.log x ^ (-gam0 c κ θ + ε) ∧
        ∏ p ∈ bandPrimes x κ θ c (Finset.univ \ T'), (1 - 2 / (p : ℝ)) ≤
            C * Real.log x ^ (-(2 * gam0 c κ θ) + ε)) ∧
      ∑ p ∈ bandPrimes x κ θ c Finset.univ, Real.log p / p ≤ C * Real.log x ^ θ ∧
      ((Nstar x κ θ c : ℝ) + 1) ^ K ≤ Real.log x ^ ε ∧
      |(Nstar x κ θ c : ℝ) - (θ - κ) * Real.log (Real.log x) / Real.log (8 * c)| ≤ 1

/-- Step 5 (line 250): if every range `(y, 2y]` with `x^{1/2}/2 ≤ y ≤ x/2` carries at most `B y`, then the sum
over `1 ≤ n ≤ x` is at most `x^{1/2} + B x` (terms of modulus at most `1`). -/
def DyadicSum : Prop :=
  ∀ (t : ℕ → ℂ) (x B : ℝ), 1 ≤ x → (∀ n : ℕ, ‖t n‖ ≤ 1) →
    (∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → 2 * y ≤ x → ‖∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊, t n‖ ≤ B * y) →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, t n‖ ≤ x ^ (1 / 2 : ℝ) + B * x

/-- The marked-band combinatorics (lines 275, 280-283) and `g_W`.
(a) `1_{ϖ(N) < K} = ∑_{|T'| < K} ∏_{i ∈ T'} (1 - 1_{ω_i(N) = 0}) ∏_{j ∉ T'} 1_{ω_j(N) = 0}`, expanded:
`∑_{|T'| < K} ∑_{U ⊆ T'} (-1)^{|U|} 1_{(N, Π_{U ∪ T'^c}) = 1}`.
(b) if `ϖ(N) < K` then `N` has no prime factor in the bands outside some `T'` with `|T'| < K`.
(c) the numbers of sets: `#{T' : |T'| < K} ≤ (N_* + 1)^K`, `#{T : |T| = K} ≤ (N_* + 1)^K`,
`#{(T', U) : |T'| < K, U ⊆ T'} ≤ (2 N_* + 2)^K`.
(d) `g_W = f 1_{(·, Π_W) = 1}` is multiplicative with values in the disc, and equals `f` at every prime
`p > exp(L^θ)` (all band primes lie below). -/
def MarkedSplit : Prop :=
  (∀ (x κ θ c : ℝ) (K N : ℕ),
    (if Amp.varpi (bands x κ θ c) N < K then (1 : ℤ) else 0) =
      ∑ T' ∈ (Finset.univ : Finset (Fin (Nstar x κ θ c))).powerset.filter (fun T' => T'.card < K),
        ∑ U ∈ T'.powerset, (-1 : ℤ) ^ U.card *
          (if Nat.Coprime N (PiW x κ θ c (U ∪ (Finset.univ \ T'))) then 1 else 0)) ∧
  (∀ (x κ θ c : ℝ) (K N : ℕ), Amp.varpi (bands x κ θ c) N < K →
    ∃ T' : Finset (Fin (Nstar x κ θ c)), T'.card < K ∧
      ∀ p ∈ bandPrimes x κ θ c (Finset.univ \ T'), ¬ p ∣ N) ∧
  (∀ (x κ θ c : ℝ) (K : ℕ),
    ((Finset.univ : Finset (Fin (Nstar x κ θ c))).powerset.filter (fun T' => T'.card < K)).card ≤
        (Nstar x κ θ c + 1) ^ K ∧
    ((Finset.univ : Finset (Fin (Nstar x κ θ c))).powersetCard K).card ≤ (Nstar x κ θ c + 1) ^ K ∧
    ∑ T' ∈ (Finset.univ : Finset (Fin (Nstar x κ θ c))).powerset.filter (fun T' => T'.card < K),
        T'.powerset.card ≤ (2 * Nstar x κ θ c + 2) ^ K) ∧
  (∀ (x κ θ c : ℝ) (W : Finset (Fin (Nstar x κ θ c))) (f : ℕ → ℂ), 1 < x → 0 < κ → 1 ≤ c →
    Mob.MultD f →
      Mob.MultD (gW f (PiW x κ θ c W)) ∧
        ∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ θ) < (p : ℝ) → gW f (PiW x κ θ c W) p = f p)

/-- Theorem thm:mobius from the intermediates: they give `Mob.Main = (Cof.CofBody → VThree → MobBody)`. -/
def RootMob : Prop :=
  AmpBridge → FormsReduction → MarkedTerm → SieveOne → BandProduct → DyadicSum → MarkedSplit → Mob.Main

/-- Theorem thm:chowla from the intermediates (the split `S1`, `S2`, `S3` with two thresholds `K'` for `N2`,
dilation `a2'`, and `K''` for `N1`, dilation `a1'`; `S3` by `SieveTwo`). -/
def RootChowla : Prop :=
  AmpBridge → FormsReduction → MarkedTerm → SieveTwo → BandProduct → DyadicSum → MarkedSplit →
    Mob.MainChowla

end MobPlan
