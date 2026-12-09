import MobDefs
import AmpDefs

/-!
# MobPlanDefs: shared definitions for the plan of Mobius (statements in `MobPlan`)

the paper (sha256 f178a5fbc47e5ee2...), sec:amp, lines 208-292. Imports by name the frozen `MobDefs`
(namespace `Mob`; through it `CofDefs`, `TypeIDefs`, `DirtyDefs`, `VsumDefs` and the rest of the chain) and
`AmpDefs` (namespace `Amp`, the definitions of Lemma lem:amp: `omega`, `varpi`, `before`, `F`, `A`, `rho`,
`NoSelectedSquare`). Only definitions and one closed proposition of pins; no proofs. `L = log x`.

* `bw x κ c i = L^κ (8c)^i` : the band parameter `w_{i+1}` of line 210, indexed from `0`
 (`bw x κ c 0 = w_1 = L^κ`, `bw x κ c (i+1) = 8c · bw x κ c i`).
* `Nstar x κ θ c` : `N_*`, the number of `i` with `c · bw x κ c i ≤ L^θ` (line 210: `N_*` maximal with
 `c w_{N_*} ≤ L^ϑ`). For `x > 1`, `c ≥ 1` this set is `{0, …, N_* - 1}` (pinned in `DefsPins`).
* `band x κ c i` : the primes of `(e^{w}, e^{c w}]`, `w = bw x κ c i` (line 210), written exactly as the band
 hypothesis of `Cof.CofBody` and as the Finset of `Band.Vsum c w`.
* `bands x κ θ c : Fin N_* → Finset ℕ` : the `N_*` bands of the standard start, as a family for the Amp pack.
 The marked-band predicate of line 215 is `1 ≤ Amp.omega (bands x κ θ c) i n`; the number of marked bands is
 `Amp.varpi (bands x κ θ c) n`; `F_T`, `A_T`, `ρ_T` are `Amp.F`, `Amp.A`, `Amp.rho` on `bands x κ θ c`.
* `TData x κ θ c T X` : the `Dirty.Data` `X` carries the bands of `T`, relabelled `0, …, |T|-1` in increasing
 order (line 837): an increasing `e : Fin X.K → Fin N_*` with image `T`, `X.band j = band x κ c (e j)` and
 `X.w j = bw x κ c (e j)`. The other fields of `X` are free (neither `Cof.CofBody` nor `TypeI.Fb` reads them).
* `bandPrimes x κ θ c W` : the primes of the bands of `W`; `PiW x κ θ c W` their product `Π_W` (line 281).
* `gW f m n = f(n) 1_{(n, m) = 1}` : with `m = Π_W` this is `g_W = f 1_{(·, Π_W) = 1}` (line 281).
* `gamT x κ θ c T f = f ρ_T` : the cofactor coefficient of `𝔉_T` (line 252), `ρ_T` cast from `ℚ` to `ℂ`.
* `dil a b = a / (a, b)` and `Delta a1 a2 b1 b2 = a_2' b_1 - a_1' b_2` (line 256), with `a_1' = dil a1 a2`,
 `a_2' = dil a2 a1`.
* `gamR a1' a2 b2 r γ h = 1_{a1' ∣ h} γ(h/a1') 1_{r (h/a1') ≡ b2 (a2)}` and `xiPsi ξ ψ p = ξ(p) ψ(p)` : the
 cofactor coefficient and the band coefficient after detecting `a ≡ r (a2)` with the characters `ψ` (line 263).
* `gam0 c κ θ = (θ - κ) log c / log(8c)` : `γ_0` of (eq:gamma).
-/

namespace MobPlan

open Finset

/-- `w_{i+1} = L^κ (8c)^i` (line 210), indexed from `0`. -/
noncomputable def bw (x κ c : ℝ) (i : ℕ) : ℝ := Real.log x ^ κ * (8 * c) ^ i

/-- `N_*` (line 210): the number of `i` with `c · w_{i+1} ≤ L^θ`. -/
noncomputable def Nstar (x κ θ c : ℝ) : ℕ := Set.ncard {i : ℕ | c * bw x κ c i ≤ Real.log x ^ θ}

/-- Band `i` (from `0`): the primes `p` with `e^{w} < p ≤ e^{c w}`, `w = bw x κ c i`; the same Finset as in the
band hypothesis of `Cof.CofBody` and in `Band.Vsum c w`. -/
noncomputable def band (x κ c : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.range (⌊Real.exp (c * bw x κ c i)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp (bw x κ c i) < (p : ℝ))

/-- The `N_*` bands, as a family `Fin N_* → Finset ℕ` for the Amp pack. -/
noncomputable def bands (x κ θ c : ℝ) : Fin (Nstar x κ θ c) → Finset ℕ := fun i => band x κ c i

/-- `X` carries the bands of `T`, relabelled in increasing order (line 837). -/
def TData (x κ θ c : ℝ) (T : Finset (Fin (Nstar x κ θ c))) (X : Dirty.Data) : Prop :=
  ∃ e : Fin X.K → Fin (Nstar x κ θ c), StrictMono e ∧ Finset.univ.image e = T ∧
    ∀ j : Fin X.K, X.band j = band x κ c (e j) ∧ X.w j = bw x κ c (e j)

/-- The primes of the bands of `W`. -/
noncomputable def bandPrimes (x κ θ c : ℝ) (W : Finset (Fin (Nstar x κ θ c))) : Finset ℕ :=
  W.biUnion (bands x κ θ c)

/-- `Π_W`, the product of the primes of the bands of `W` (line 281). -/
noncomputable def PiW (x κ θ c : ℝ) (W : Finset (Fin (Nstar x κ θ c))) : ℕ :=
  ∏ p ∈ bandPrimes x κ θ c W, p

/-- `f(n) 1_{(n, m) = 1}`; `gW f (PiW x κ θ c W)` is `g_W = f 1_{(·, Π_W) = 1}` (line 281). -/
def gW (f : ℕ → ℂ) (m n : ℕ) : ℂ := if Nat.Coprime n m then f n else 0

/-- `f ρ_T` (line 252). -/
noncomputable def gamT (x κ θ c : ℝ) (T : Finset (Fin (Nstar x κ θ c))) (f : ℕ → ℂ) (h : ℕ) : ℂ :=
  f h * ((Amp.rho (bands x κ θ c) T h : ℚ) : ℂ)

/-- `a / (a, b)`: `a_1' = dil a1 a2`, `a_2' = dil a2 a1` (line 256). -/
def dil (a b : ℕ) : ℕ := a / Nat.gcd a b

/-- `Δ = a_2' b_1 - a_1' b_2` (line 256). -/
def Delta (a1 a2 : ℕ) (b1 b2 : ℤ) : ℤ := (dil a2 a1 : ℤ) * b1 - (dil a1 a2 : ℤ) * b2

/-- `γ_r(h) = 1_{a1' ∣ h} γ(h/a1') 1_{r (h/a1') ≡ b2 (a2)}` (line 263). -/
noncomputable def gamR (a1' a2 : ℕ) (b2 : ℤ) (r : ℕ) (γ : ℕ → ℂ) (h : ℕ) : ℂ :=
  if a1' ∣ h ∧ (r : ℤ) * ((h / a1' : ℕ) : ℤ) ≡ b2 [ZMOD (a2 : ℤ)] then γ (h / a1') else 0

/-- `(ξψ)(p) = ξ(p) ψ(p)` (line 263). -/
noncomputable def xiPsi {q : ℕ} (ξ : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (p : ℕ) : ℂ := ξ p * ψ (p : ZMod q)

/-- `γ_0 = (θ - κ) log c / log(8c)` (eq:gamma). -/
noncomputable def gam0 (c κ θ : ℝ) : ℝ := (θ - κ) * Real.log c / Real.log (8 * c)

/-- Pins of the definitions above.
(1)-(2) the recursion `w_1 = L^κ`, `w_{i+1} = 8c w_i`;
(3) `N_*` is the length of the initial segment `{i : c w_{i+1} ≤ L^θ}`, for `x > 1`, `c ≥ 1`;
(4) two values of `N_*` at `x = e^16`, `κ = 1/2`, `c = 2` (`w_1 = 4`, `c w_{i+1} = 8 · 16^i`): `θ = 1` gives `1`,
 `θ = 2` gives `2`;
(5) membership in a band, for all reals; (6) the band `(e, e^2]` of `x = e`, `κ = 1`, `c = 2` is `{3, 5, 7}`;
(7) for every `T` there is a `Dirty.Data` carrying its bands, and (8) it has `|T|` bands, the `j`-th being a band
 of `T`;
(9) membership in `bandPrimes`; (10) `dil`, `Delta` at `(a1, a2) = (6, 4)` (`(a1, a2) = 2`) and with the forms
 exchanged; (11) `gamR` at `a1' = 3`, `a2 = 4`, `b2 = 1`, `r = 1`; (12) `gW` at `m = 6`;
(13) `γ_0 = 1/2` at `c = 8`, `κ = 0`, `θ = 1`. -/
def DefsPins : Prop :=
  (∀ x κ c : ℝ, bw x κ c 0 = Real.log x ^ κ) ∧
  (∀ (x κ c : ℝ) (i : ℕ), bw x κ c (i + 1) = 8 * c * bw x κ c i) ∧
  (∀ x κ θ c : ℝ, 1 < x → 1 ≤ c → ∀ i : ℕ, i < Nstar x κ θ c ↔ c * bw x κ c i ≤ Real.log x ^ θ) ∧
  Nstar (Real.exp 16) (1 / 2) 1 2 = 1 ∧ Nstar (Real.exp 16) (1 / 2) 2 2 = 2 ∧
  (∀ (x κ c : ℝ) (i p : ℕ), p ∈ band x κ c i ↔
      p.Prime ∧ Real.exp (bw x κ c i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * bw x κ c i)) ∧
  band (Real.exp 1) 1 2 0 = {3, 5, 7} ∧
  (∀ (x κ θ c : ℝ) (T : Finset (Fin (Nstar x κ θ c))), ∃ X : Dirty.Data, TData x κ θ c T X) ∧
  (∀ (x κ θ c : ℝ) (T : Finset (Fin (Nstar x κ θ c))) (X : Dirty.Data), TData x κ θ c T X →
      X.K = T.card ∧ ∀ j : Fin X.K, ∃ i ∈ T, X.band j = bands x κ θ c i) ∧
  (∀ (x κ θ c : ℝ) (W : Finset (Fin (Nstar x κ θ c))) (p : ℕ),
      p ∈ bandPrimes x κ θ c W ↔ ∃ i ∈ W, p ∈ band x κ c i) ∧
  dil 6 4 = 3 ∧ dil 4 6 = 2 ∧ Delta 6 4 1 2 = -4 ∧ Delta 4 6 2 1 = 4 ∧
  (∀ γ : ℕ → ℂ, gamR 3 4 1 1 γ 3 = γ 1 ∧ gamR 3 4 1 1 γ 15 = γ 5 ∧ gamR 3 4 1 1 γ 6 = 0 ∧
      gamR 3 4 1 1 γ 4 = 0) ∧
  (∀ f : ℕ → ℂ, gW f 6 5 = f 5 ∧ gW f 6 4 = 0 ∧ gW f 6 1 = f 1) ∧
  gam0 8 0 1 = 1 / 2

end MobPlan
