import OmFinalDefs

/-!
# OmFinalPlan: intermediate specifications for Corollary 11 (`cor:additive`, second part)

Interface specifications only; proofs are supplied in the companion modules.

Imports `OmFinalDefs` only. `L = log x`, `y = log L`, `Ω = cardFactors`, `ω = cardDistinctFactors`,
`v_w = SqModel.vw 2 w`, `α = al k x = ((k : ℝ) − 1)/y` (real subtraction), `k − 1` in exponents and factorials is
natural subtraction (as in `OmFinal.shape` and `OmegaSD.SDBody`).

Definitions: `IsSqfull`, `Split`, `sqf` (the squarefull part), `W` (the weight `(3/2)^Ω 2^ω`), `Qf`, `rf`, `Ef`, `dl`,
`al`, `SL` (the Λ-sum of (eq:omegacompare)), `SV` (its model sum); `DefsPin` pins the arithmetic ones.

(R) lem:romega. `R2` prime powers; `R3` the squarefull decomposition; `R3S` the weighted count of squarefull
numbers; `R4` the tail `sqf N > (log X)^80`; `R5`, `R6` the two Pollack instances for ONE `d ≤ (log X)^80`, constants
before `X, r, w, P, d`. Root of `OmFinal.MainRomega` (proof assumes, in this order):
 TruncPlan.RecipAbs, R2, R3, R3S, R4, R5, R6.
(F) the corollary with `x/L²`. `F0` the exponent function; `F3` finite Fourier inversion; `F4` the unmarked
integers on ONE range `(y, 2y]`; `F5` (eq:omegacompare); `F6` the model sum (ReindexPin + SDBody at `X = x`);
`F7` the product facts (`G ≥ g > 0`, `|Gw − G| ≤ (C/w) G`) and `Γ(1+α) ≤ 6`; `F8` removal of `log p`; `F9` the lower
bound for `mainX`. Root of `OmFinal.MainFinal` (proof assumes): OmFinal.CombPin, F0, F5, F6, F7, F8, F9.
Root of `OmFinal.MainFinalPi` (proof assumes): OmFinal.MainPin.
Used inside proofs (through `--uses`): R2 ← CramerPlan.PrimePowers; R4 ← R3, R3S; R5, R6 ← Trunc.DCClass,
TruncPlan.RecipAbs; F4 ← F0, MobPlan.BandProduct, MobPlan.MarkedSplit, MobPlan.AmpBridge; F5 ← F3, F4,
CramerPlan.Params; F6 ← OmFinal.ReindexPin, SqModel.VwBounds; F7 ← OmFinal.GConvPin; F8 ← CramerPlan.PrimePowers;
F9 ← F0, F7, OmegaSDPlan.StirlingUpper.
-/

namespace OmFinalPlan

open Finset

/-! ## Definitions -/

/-- `d` is squarefull: every prime factor of `d` divides it at least twice. (`IsSqfull 0` and `IsSqfull 1` hold.) -/
def IsSqfull (d : ℕ) : Prop := ∀ p ∈ d.primeFactors, p ^ 2 ∣ d

instance (d : ℕ) : Decidable (IsSqfull d) := by unfold IsSqfull; infer_instance

/-- `N = d m` with `m = N / d` squarefree and coprime to `d`. -/
def Split (d N : ℕ) : Prop := d ∣ N ∧ Squarefree (N / d) ∧ Nat.Coprime d (N / d)

instance (d N : ℕ) : Decidable (Split d N) := by unfold Split; infer_instance

/-- The squarefull part `∏_{p ∣ N, p² ∣ N} p^{v_p(N)}` of `N`; `sqf 0 = 1`. -/
def sqf (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 ≤ N.factorization p), p ^ N.factorization p

/-- The weight `W(d) = (3/2)^{Ω(d)} 2^{ω(d)}` of a squarefull part. -/
noncomputable def W (d : ℕ) : ℝ :=
  (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors d * (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d

/-- `Q(α) = α log α − α + 1`. -/
noncomputable def Qf (α : ℝ) : ℝ := α * Real.log α - α + 1

/-- `r(α) = min(2α, 3/2)`. -/
noncomputable def rf (α : ℝ) : ℝ := min (2 * α) (3 / 2)

/-- `E(α) = r(α)/2 − 1 − α log r(α) + Q(α)`. -/
noncomputable def Ef (α : ℝ) : ℝ := rf α / 2 - 1 - α * Real.log (rf α) + Qf α

/-- `δ(a) = min(a log 2, 9/4 − 3 log 2)/3`, so that `E ≤ −3δ(a)` on `[a, 3]`. -/
noncomputable def dl (a : ℝ) : ℝ := min (a * Real.log 2) (9 / 4 - 3 * Real.log 2) / 3

/-- `α = (k − 1)/log log x`, with the real subtraction `(k : ℝ) − 1`. -/
noncomputable def al (k : ℕ) (x : ℝ) : ℝ := ((k : ℝ) - 1) / Real.log (Real.log x)

/-- The Λ-sum of (eq:omegacompare): `∑_{x/2^J < n ≤ x} Λ(n) 1_{Ω(n+2)=k}` (floors). -/
noncomputable def SL (x : ℝ) (J k : ℕ) : ℝ :=
  ∑ n ∈ Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊,
    if ArithmeticFunction.cardFactors (n + 2) = k then ArithmeticFunction.vonMangoldt n else 0

/-- The model sum of (eq:omegacompare): `∑_{x/2^J < n ≤ x, n odd} v_w(n+2) 1_{Ω(n+2)=k}` (floors). -/
noncomputable def SV (x w : ℝ) (J k : ℕ) : ℝ :=
  ∑ n ∈ (Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊).filter (fun n : ℕ => Odd n),
    if ArithmeticFunction.cardFactors (n + 2) = k then SqModel.vw 2 w (n + 2) else 0

/-- PIN of the definitions: `sqf` at `72 = 2³3²`, `12`, `45`, `30`, `1`, `0`; `Split`, `IsSqfull` at small
arguments; `W 12 = (3/2)³ 2² = 27/2`, `W 1 = 1`; `Q(1) = 0`, `r(1/2) = 1`, `r(1) = 3/2`. -/
def DefsPin : Prop :=
  sqf 72 = 72 ∧ sqf 12 = 4 ∧ sqf 45 = 9 ∧ sqf 30 = 1 ∧ sqf 1 = 1 ∧ sqf 0 = 1 ∧
  IsSqfull 72 ∧ ¬ IsSqfull 12 ∧ Split 4 12 ∧ ¬ Split 2 12 ∧ Split 9 45 ∧ ¬ Split 3 45 ∧
  W 12 = 27 / 2 ∧ W 1 = 1 ∧ Qf 1 = 0 ∧ rf (1 / 2) = 1 ∧ rf 1 = 3 / 2

/-! ## (R) Lemma lem:romega -/

/-- (R2) The `n` of `(X, 2X]` that are not prime (Λ ≠ 0 only at `p^j`, `j ≥ 2`) contribute `≤ C X/log X` to the
first sum of `RomegaBody`, uniformly in `0 < r ≤ 3/2` (the condition on `P` is dropped: terms are `≥ 0`). -/
def R2 : Prop :=
  ∃ C X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ r : ℝ, 0 < r → r ≤ 3 / 2 →
    ∑ n ∈ (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n : ℕ => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
      C * X / Real.log X

/-- (R3) The squarefull decomposition: for `N ≥ 1` the squarefull `d` with `N = d m`, `m` squarefree, `(d, m) = 1`
exists, is unique, and is `sqf N`. -/
def R3 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ d : ℕ, (IsSqfull d ∧ Split d N) ↔ d = sqf N

/-- (R3)/(R4) The weighted count of odd squarefull numbers: `∑_{d sqfull, odd} (3/2)^{Ω(d)} 2^{ω(d)} d^{−19/20}`
converges (bounded partial sums). -/
def R3S : Prop :=
  ∃ S : ℝ, ∀ M : ℕ,
    ∑ d ∈ (Icc 1 M).filter (fun d : ℕ => IsSqfull d ∧ Odd d), W d * (d : ℝ) ^ (-(19 / 20 : ℝ)) ≤ S

/-- (R4) The tail: the `n` (resp. `N`) whose squarefull part exceeds `(log X)^80` contribute `≤ C X/log X` to the
two sums of `RomegaBody` (conditions on `P` dropped), uniformly in `0 < r ≤ 3/2` and `w ≥ 3`. -/
def R4 : Prop :=
  ∃ C X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ r w : ℝ, 0 < r → r ≤ 3 / 2 → 3 ≤ w →
    ∑ n ∈ (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
        (fun n : ℕ => n.Prime ∧ Real.log X ^ (80 : ℕ) < (sqf (n + 2) : ℝ)),
        ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) +
      ∑ N ∈ (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter
        (fun N : ℕ => Odd N ∧ Real.log X ^ (80 : ℕ) < (sqf N : ℝ)),
        SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N ≤
      C * X / Real.log X

/-- (R5) First sum, ONE `d` with `1 ≤ d ≤ (log X)^80` (squarefull or not): Pollack's theorem in the variable
`m = (n+2)/d`. `C, X0` come before `X, r, P, d`. -/
def R5 : Prop :=
  Trunc.Pollack11 →
  ∃ C X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ r : ℝ, 0 < r → r ≤ 3 / 2 →
    ∀ P : Finset ℕ, (∀ q ∈ P, q.Prime ∧ 2 < q ∧ (q : ℝ) ≤ X) →
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log X ^ (80 : ℕ) →
      ∑ n ∈ (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
          (fun n : ℕ => n.Prime ∧ Split d (n + 2) ∧ ∀ q ∈ P, ¬ q ∣ n + 2),
          ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) ≤
        C * W d * (X / d) * Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ)))

/-- (R6) Second sum, ONE `d` with `1 ≤ d ≤ (log X)^80`: Pollack's theorem with no classes (`k = 0`).
`C, X0` come before `X, r, w, P, d`. -/
def R6 : Prop :=
  Trunc.Pollack11 →
  ∃ C X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ r w : ℝ, 0 < r → r ≤ 3 / 2 → 3 ≤ w →
    ∀ P : Finset ℕ, (∀ q ∈ P, q.Prime ∧ 2 < q ∧ (q : ℝ) ≤ X) →
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log X ^ (80 : ℕ) →
      ∑ N ∈ (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter (fun N : ℕ => Odd N ∧ Split d N ∧ ∀ q ∈ P, ¬ q ∣ N),
          SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N ≤
        C * W d * (X / d) * Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ)))

/-! ## (F) the corollary with `x/L²` -/

/-- (F0) `E(α) ≤ −3δ(a)` on `[a, 3]`; `0 ≤ Q ≤ 13/10` on `(0, 3]`; `0 < δ(a) ≤ 1/10`. -/
def F0 : Prop :=
  (∀ a α : ℝ, 0 < a → a ≤ α → α ≤ 3 → Ef α ≤ -(3 * dl a)) ∧
  (∀ α : ℝ, 0 < α → α ≤ 3 → 0 ≤ Qf α ∧ Qf α ≤ 13 / 10) ∧
  (∀ a : ℝ, 0 < a → 0 < dl a ∧ dl a ≤ 1 / 10)

/-- (F3) Finite Fourier inversion in `z` (average over roots of unity of an order above `k` and every `e n`). -/
def F3 : Prop :=
  ∀ (s : Finset ℕ) (a : ℕ → ℂ) (e : ℕ → ℕ) (B0 : ℝ) (k : ℕ),
    (∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ s, a n * z ^ e n‖ ≤ B0) →
      ‖∑ n ∈ s.filter (fun n : ℕ => e n = k), a n‖ ≤ B0

/-- (F4) The unmarked integers (`ϖ(n+2) < K0`, bands cut at `x`) with `Ω(n+2) = k` on ONE range `(y, 2y]`,
`x^{1/2}/2 ≤ y ≤ x`, both sums. `C, x0` come after `a, b, c, κ, θ, K0` and before `x, y, w, k`. -/
def F4 : Prop :=
  OmFinal.RomegaBody → Mob.VThree →
  ∀ a b : ℝ, 0 < a → a ≤ b → b < 3 →
  ∀ c κ θ : ℝ, 2 ≤ c → 0 < κ → κ < θ → θ < 1 → 1 / 2 - dl a / 4 < MobPlan.gam0 c κ θ →
  ∀ K0 : ℕ, ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
    ∀ w : ℝ, 3 ≤ w → w ≤ y → ∀ k : ℕ, a ≤ al k x → al k x ≤ b →
      ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
          (if Amp.varpi (MobPlan.bands x κ θ c) (n + 2) < K0 ∧
              ArithmeticFunction.cardFactors (n + 2) = k then ArithmeticFunction.vonMangoldt n else 0) ≤
        C * y * Real.log x ^ (-(Qf (al k x)) - 2 * dl a) ∧
      ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
          (if Amp.varpi (MobPlan.bands x κ θ c) (n + 2) < K0 ∧
              ArithmeticFunction.cardFactors (n + 2) = k then SqModel.vw 2 w (n + 2) else 0) ≤
        C * y * Real.log x ^ (-(Qf (al k x)) - 2 * dl a)

/-- (F5) (eq:omegacompare): for `L^B ≤ w ≤ exp(L^{1/2})`, `w ≥ 3`, and `J` with `L³ ≤ 2^J ≤ 2L³`,
`|SL − SV| ≤ C x L^{−Q(α)−2δ(a)}`. `B, C, x0` come after `a, b` and before `x, w, J, k`. -/
def F5 : Prop :=
  OmFinal.RomegaBody → Mob.VThree → OmFinal.CombBody →
  ∀ a b : ℝ, 0 < a → a ≤ b → b < 3 →
    ∃ B C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ, 3 ≤ w → Real.log x ^ B ≤ w →
      w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ∀ J : ℕ, Real.log x ^ 3 ≤ (2 : ℝ) ^ J → (2 : ℝ) ^ J ≤ 2 * Real.log x ^ 3 →
      ∀ k : ℕ, a ≤ al k x → al k x ≤ b →
        |SL x J k - SV x w J k| ≤ C * x * Real.log x ^ (-(Qf (al k x)) - 2 * dl a)

/-- (F6) The model sum against `SDBody` at `X = x` (through `ReindexPin`), the ends `N ≤ ⌊x/2^J⌋ + 2` and
`⌊x⌋ < N ≤ ⌊x⌋ + 2` bounded trivially (`v_w ≤ c(w) ≪ log w ≤ L^{1/2}`). -/
def F6 : Prop :=
  OmegaSD.SDBody → Cof2Plan.PrimeBounds →
  ∀ a b : ℝ, 0 < a → a ≤ b → b < 3 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ, 3 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ∀ J : ℕ, Real.log x ^ 3 ≤ (2 : ℝ) ^ J → ∀ k : ℕ, a ≤ al k x → al k x ≤ b →
        |SV x w J k - x / Real.log x * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            (OmegaSD.Gw w (al k x) / Real.Gamma (1 + al k x))| ≤
          C * (x / Real.log x) * (Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
              ((k : ℝ) / Real.log (Real.log x) ^ 2 + 1 / w) +
            C * x * Real.log x ^ (-(5 / 2 : ℝ))

/-- (F7) The product facts, uniformly on `0 ≤ α < 3` (multipliability is `OmFinal.GConvPin`, used through
`--uses`): `G ≥ g > 0`, `|Gw w α − G α| ≤ (C/w) G α` for `w ≥ 3`; and `0 < Γ(1+α) ≤ 6` on `[0, 3]`. -/
def F7 : Prop :=
  (∃ C g : ℝ, 0 < g ∧ ∀ α : ℝ, 0 ≤ α → α < 3 →
    g ≤ OmFinal.G α ∧ ∀ w : ℝ, 3 ≤ w → |OmegaSD.Gw w α - OmFinal.G α| ≤ C / w * OmFinal.G α) ∧
  (∀ α : ℝ, 0 ≤ α → α ≤ 3 → 0 < Real.Gamma (1 + α) ∧ Real.Gamma (1 + α) ≤ 6)

/-- (F8) Removal of `log p`: `|cnt k x − SL/L| ≤ C (log L/L)(SL/L) + C x/L³`, uniformly in `k`. -/
def F8 : Prop :=
  ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ J : ℕ, Real.log x ^ 3 ≤ (2 : ℝ) ^ J → (2 : ℝ) ^ J ≤ 2 * Real.log x ^ 3 →
    ∀ k : ℕ,
      |(OmFinal.cnt k x : ℝ) - SL x J k / Real.log x| ≤
        C * (Real.log (Real.log x) / Real.log x) * (SL x J k / Real.log x) + C * x / Real.log x ^ 3

/-- (F9) The main term from below: `mainX k x ≥ c x L^{−1−Q(α)}/(3y + 1)^{1/2}` for `a ≤ α ≤ b`. -/
def F9 : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → b < 3 → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∀ k : ℕ,
    a ≤ al k x → al k x ≤ b →
      c * x * Real.log x ^ (-1 - Qf (al k x)) / Real.sqrt (3 * Real.log (Real.log x) + 1) ≤ OmFinal.mainX k x

end OmFinalPlan
