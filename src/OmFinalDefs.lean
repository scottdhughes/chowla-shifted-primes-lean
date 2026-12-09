import OmModelDefs
import OmegaSDDefs

/-!
# Frozen definitions for OmFinal (the paper: Corollary cor:additive, second part, and Lemma lem:romega)

the paper (sha256 f178a5fbc47e5ee2...): Corollary cor:additive, second part (lines 166-175: the number of
primes `p ≤ x` with `Ω(p + 2) = k`); Lemma lem:romega (lines 441-446, proof 448-450); the proof of the corollary
(lines 478-498).

Imports the frozen `OmModelDefs` (OmModel: `OmModel.MarkedCofBody`, `OmModel.MarkedModelBody`; through it
the chain, among it `SqModel.vw`, `Trunc.Pollack11`, `Mob.VThree`, `Cof2Plan.PrimeBounds`) and the frozen
`OmegaSDDefs` (OmegaSD: `OmegaSD.SDBody`, `OmegaSD.gfac`). Only definitions; no proofs.
`Ω = ArithmeticFunction.cardFactors`, `L = log x`, `y = log L`.

* `gAll α q` : the factor of `𝔊(α)` at `q` as a function on all natural numbers: `OmegaSD.gfac α q` at the odd
 primes, `1` elsewhere. `G α = 2^{1−α} ∏' q, gAll α q` : the function `𝔊` of line 168 (Mathlib's `tprod`).
* `cnt k x` : the number of primes `p ≤ x` with `Ω(p + 2) = k`.
* `mainX k x = (x/L²) (y^{k−1}/(k−1)!) 𝔊(α)/Γ(1+α)`, `α = (k−1)/y`; `mainPi k x` : the same with `π(x)/L` in
 place of `x/L²` (the paper's main term, line 174).
* `RomegaBody` : Lemma lem:romega. There are `K, X0` such that for `X ≥ X0`, every `0 < r ≤ 3/2`, every
 `3 ≤ w ≤ X` and every finite set `P` of odd primes `≤ X` (the paper's `Π` is their product, `V = ∑_{q ∈ P} 1/q`):
 `∑_{X<n≤2X} Λ(n) r^{Ω(n+2)} 1_{(n+2,Π)=1} + ∑_{X<N≤3X, N odd, (N,Π)=1} v_w(N) r^{Ω(N)} ≤ K X (log X)^{r−1} e^{−rV}`.
 `v_w = SqModel.vw 2 w`. `K, X0` do not depend on `r, w, P`.
* `FinalBody` : the corollary with `x/L²`: for `0 < a ≤ b < 3` and `ε > 0` there is `x0` such that for `x ≥ x0`
 and every `k` with `a ≤ (k−1)/y ≤ b`: `|cnt k x − mainX k x| ≤ ε mainX k x`. ("`α` in a compact subset of
 `(0,3)`" is `a ≤ α ≤ b`; "`∼`" is the relative error `ε`, uniformly in `k`.)
* `PNT` : a NAMED INPUT, the prime number theorem: `|π(x) − x/log x| ≤ ε x/log x` for `x ≥ x0(ε)`.
* `FinalPiBody` : the corollary as printed, with `π(x)/L`.
* Targets: `MainRomega := Trunc.Pollack11 → RomegaBody`;
 `MainFinal := RomegaBody → OmModel.MarkedCofBody → OmModel.MarkedModelBody → OmegaSD.SDBody → Mob.VThree →
 Cof2Plan.PrimeBounds → FinalBody`; `MainFinalPi := PNT → FinalBody → FinalPiBody`.
* `CombBody` : the two marked comparisons of OmModel combined, with ONE `K_0` and one exponent `B`,
 uniformly in `|z| = 1`: `|∑_{y<n≤2y} Λ(n) z^{Ω(n+2)} 1_{ϖ(n+2) ≥ K_0} − ∑_{y<n≤2y, n odd} z^{Ω(n+2)} v_w(n+2)
 1_{ϖ(n+2) ≥ K_0}| ≤ K y L^{−A}`. `CombPin := OmModel.MarkedCofBody → OmModel.MarkedModelBody → CombBody` and
 `ReindexPin` (the model sum in the variable `N = n + 2`, with `v_w = Π(w) h_w`) are proved by the top-level audit.
* Pins: `GPin` (`gAll` at small arguments; `𝔊(1) = 1`), `GConvPin` (the product is multipliable for
 `0 ≤ α < 3` and `𝔊 > 0` on `(0,3)`; not proved by the top-level audit), `CntPin` (values of `cnt` at the heights `20` and `50`, which are not primes; `43` is a
 term of the last one), `MainPin` (the main terms unfolded).
-/

namespace OmFinal

open Finset

/-- The factor of `𝔊(α)` at `q`: `OmegaSD.gfac α q` at the odd primes, `1` elsewhere. -/
noncomputable def gAll (α : ℝ) (q : ℕ) : ℝ := if q.Prime ∧ 2 < q then OmegaSD.gfac α q else 1

/-- `𝔊(α) = 2^{1−α} ∏_{q>2} (1 − α/q)^{−1} (1 − 1/q)^α (1 − (1−α)/(q−1)²)` (line 168). -/
noncomputable def G (α : ℝ) : ℝ := (2 : ℝ) ^ (1 - α) * ∏' q : ℕ, gAll α q

/-- The number of primes `p ≤ x` with `Ω(p + 2) = k`. -/
noncomputable def cnt (k : ℕ) (x : ℝ) : ℕ :=
  ((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ ArithmeticFunction.cardFactors (p + 2) = k)).card

/-- `(y^{k−1}/(k−1)!) 𝔊(α)/Γ(1+α)`, `y = log log x`, `α = (k−1)/y`. -/
noncomputable def shape (k : ℕ) (x : ℝ) : ℝ :=
  Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ) *
    (G (((k : ℝ) - 1) / Real.log (Real.log x)) /
      Real.Gamma (1 + ((k : ℝ) - 1) / Real.log (Real.log x)))

/-- The main term with `x/L²`. -/
noncomputable def mainX (k : ℕ) (x : ℝ) : ℝ := x / Real.log x ^ 2 * shape k x

/-- The main term as printed (line 174): `(π(x)/L) (y^{k−1}/(k−1)!) 𝔊(α)/Γ(1+α)`. -/
noncomputable def mainPi (k : ℕ) (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log x * shape k x

/-- Lemma lem:romega (lines 441-446). -/
def RomegaBody : Prop :=
  ∃ K X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ r w : ℝ, 0 < r → r ≤ 3 / 2 → 3 ≤ w → w ≤ X →
    ∀ P : Finset ℕ, (∀ q ∈ P, q.Prime ∧ 2 < q ∧ (q : ℝ) ≤ X) →
      ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          (if ∀ q ∈ P, ¬ q ∣ n + 2 then
            ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) else 0) +
        ∑ N ∈ (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter (fun N : ℕ => Odd N ∧ ∀ q ∈ P, ¬ q ∣ N),
          SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N ≤
        K * X * Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ)))

/-- Corollary cor:additive, second part, with `x/L²` for `π(x)/L`. -/
def FinalBody : Prop :=
  ∀ a b ε : ℝ, 0 < a → a ≤ b → b < 3 → 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ k : ℕ,
    a ≤ ((k : ℝ) - 1) / Real.log (Real.log x) → ((k : ℝ) - 1) / Real.log (Real.log x) ≤ b →
      |(cnt k x : ℝ) - mainX k x| ≤ ε * mainX k x

/-- NAMED INPUT: the prime number theorem. -/
def PNT : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x| ≤ ε * (x / Real.log x)

/-- Corollary cor:additive, second part, as printed (line 174). -/
def FinalPiBody : Prop :=
  ∀ a b ε : ℝ, 0 < a → a ≤ b → b < 3 → 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ k : ℕ,
    a ≤ ((k : ℝ) - 1) / Real.log (Real.log x) → ((k : ℝ) - 1) / Real.log (Real.log x) ≤ b →
      |(cnt k x : ℝ) - mainPi k x| ≤ ε * mainPi k x

/-- TARGET: Lemma lem:romega from Pollack's theorem. -/
def MainRomega : Prop := Trunc.Pollack11 → RomegaBody

/-- TARGET: the corollary (with `x/L²`) from Lemma lem:romega, the two marked comparisons, the evaluation of the
model sum, and two closed band and Mertens statements of the chain. -/
def MainFinal : Prop :=
  RomegaBody → OmModel.MarkedCofBody → OmModel.MarkedModelBody → OmegaSD.SDBody → Mob.VThree →
    Cof2Plan.PrimeBounds → FinalBody

/-- TARGET: the corollary as printed, from the prime number theorem. -/
def MainFinalPi : Prop := PNT → FinalBody → FinalPiBody

/-- The two marked comparisons of OmModel with one `K_0` and one exponent `B` (lines 388-391, 480). -/
def CombBody : Prop :=
  ∀ A : ℝ, 0 < A → ∀ (c κ θ θ' : ℝ), 2 ≤ c → 0 < κ → κ < θ → θ < θ' → 2 * θ' + 3 * κ < 1 →
    ∃ (B : ℝ) (K0 : ℕ), 1 ≤ K0 ∧ ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (z : ℂ) (w : ℝ), ‖z‖ = 1 → Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
            (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * OmModel.zOm z (n + 2) else 0) -
          ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
            (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
              OmModel.zOm z (n + 2) * ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) else 0)‖ ≤
          K * y * Real.log x ^ (-A)

/-- PIN (proved by the top-level audit): the two frozen bodies of OmModel give `CombBody`. -/
def CombPin : Prop := OmModel.MarkedCofBody → OmModel.MarkedModelBody → CombBody

/-- PIN (proved by the top-level audit): the model sum in the variable `N = n + 2`, with `v_w = Π(w) h_w` for `w ≥ 2`. -/
def ReindexPin : Prop :=
  ∀ (a b : ℕ) (w : ℝ), 2 ≤ w → ∀ g : ℕ → ℂ,
    ∑ n ∈ (Ioc a b).filter (fun n : ℕ => Odd n), g (n + 2) * ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) =
      ((OmegaSD.PiW w : ℝ) : ℂ) *
        ∑ N ∈ (Ioc (a + 2) (b + 2)).filter (fun N : ℕ => Odd N), g N * ((OmegaSD.hw w N : ℝ) : ℂ)

/-- PIN: `gAll` at small arguments, at `α = 1` and `α = 0`, and `𝔊(1) = 1`. -/
def GPin : Prop :=
  (∀ α : ℝ, gAll α 0 = 1 ∧ gAll α 1 = 1 ∧ gAll α 2 = 1 ∧ gAll α 4 = 1 ∧ gAll α 3 = OmegaSD.gfac α 3 ∧
    gAll α 5 = OmegaSD.gfac α 5) ∧
  (∀ q : ℕ, gAll 1 q = 1) ∧ G 1 = 1 ∧
  (∀ q : ℕ, q.Prime → 2 < q → gAll 0 q = 1 - 1 / ((q : ℝ) - 1) ^ 2)

/-- PIN: the product of `𝔊(α)` is multipliable for `0 ≤ α < 3`, and `𝔊 > 0` on `(0, 3)`. -/
def GConvPin : Prop :=
  (∀ α : ℝ, 0 ≤ α → α < 3 → Multipliable (gAll α)) ∧
  (∀ α : ℝ, 0 < α → α < 3 → 0 < G α)

/-- PIN: values of `cnt`. The primes `p ≤ 50` give `p + 2 = 4, 5, 7, 9, 13, 15, 19, 21, 25, 31, 33, 39, 43, 45,
49` with `Ω = 2, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 3, 2`. -/
def CntPin : Prop :=
  cnt 1 20 = 4 ∧ cnt 2 20 = 4 ∧ cnt 3 20 = 0 ∧ cnt 1 50 = 6 ∧ cnt 2 50 = 8 ∧ cnt 3 50 = 1 ∧ cnt 0 50 = 0 ∧
  cnt 2 2 = 1 ∧ cnt 2 (3 / 2) = 0

/-- PIN: the main terms unfolded. -/
def MainPin : Prop :=
  (∀ (k : ℕ) (x : ℝ), mainX k x = x / Real.log x ^ 2 *
    (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
      G (((k : ℝ) - 1) / Real.log (Real.log x)) /
        Real.Gamma (1 + ((k : ℝ) - 1) / Real.log (Real.log x))) ∧
  (∀ (k : ℕ) (x : ℝ), mainPi k x * (x / Real.log x) = mainX k x * (Nat.primeCounting ⌊x⌋₊ : ℝ)) ∧
  (∀ x : ℝ, shape 1 x = G 0) ∧
  (∀ x : ℝ, shape 2 x = Real.log (Real.log x) * (G (1 / Real.log (Real.log x)) /
    Real.Gamma (1 + 1 / Real.log (Real.log x))))

end OmFinal
