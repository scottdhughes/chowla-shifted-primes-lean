import TruncDefs

/-!
# TruncPlan: the frozen intermediates of Trunc

Imports only the frozen `TruncDefs` (namespace `Trunc`; through it `Cof2Defs`, `CofDefs`, `TypeIDefs`, `RoughDefs`,
`MsDefs`, `DirtyDefs`, `EndDefs`). Fresh namespace `TruncPlan`. Only definitions and closed `Prop`s; no proofs. the paper lines 310-341.
`L = log x`, `d_C = TypeI.tau C`, `N = 𝔞n + ν`, `𝔉 = TypeI.Fb X (sig ξ) γ`, `A_T` = the tuples
`(i : Fin X.K) → {p // p ∈ P X i}` with `a = TypeI.av a`.

New definitions (nothing here is defined elsewhere in the chain, TruncDefs or the packs):
* `gLow V γ` : `γ₁ = γ 1_{h ≥ 1} 1_{|γ| ≤ V}` (line 315, with `γ` first replaced by `γ 1_{h ≥ 1}`);
* `gHigh V γ` : `γ₂ = γ 1_{h ≥ 1} 1_{|γ| > V}`, so that `γ 1_{h ≥ 1} = γ₁ + γ₂`;
* `WS X ω ξ γ 𝔞 ν x = ∑_{⌊x⌋ < n ≤ ⌊2x⌋} ω(n) 𝔉(𝔞n + ν)` with a complex weight `ω`. With `ω = g` it is the sum of
 `Trunc.Body1`, with `ω n = ((Λ n − Λ_w n : ℝ) : ℂ)` the sum of `Trunc.Body2` (both by `rfl`). (`Cof2Plan.Sn` has a
 real weight only, so it cannot carry `Body1`'s `g`.)

The statements, by step of the top-level audit's route (each closed; meant to be true exactly as written):
* (1a) `PrimePow` : `d_C(p^j) ≤ C^j` (C ≥ 1).
* (1b) `SqLe` : `d_C(n)^2 ≤ d_{C^2}(n)`, every `C`, every `n`.
* (1c) is `Trunc.DCMoment` (frozen in TruncDefs).
* (1d) `TauLePow` : `d_C(n) ≤ d(n)^{C-1}`; `Div2` : `d(n) ≤ A(ε) n^ε`; `DivBound` : `d_C(n) ≤ A(ε) n^ε`.
* (2) `BandSum` : `V_i ≤ log c + D/w_i` for a band of the shape of `Cof.CofBody` with `w_i ≥ log 2` (the mertens
 pack's `|Band.Vsum c w − log c| ≤ C/w`, since `V_i = Band.Vsum c w_i` for such a band);
 `RecipAbs` : `|∑_{p≤y} 1/p − log log y| ≤ D` (y ≥ 2); `CZExp` : `cZ w ≤ exp(1 + ∑_{p≤w} 1/p)` (every w);
 `CZLog` : `cZ w ≤ D L` whenever `L ≥ 1` and `w ≤ e^L`.
* (4) the reduction: `FbSplit` (`𝔉` is unchanged when `γ` is replaced by `γ 1_{h≥1} = γ₁ + γ₂`, for `N ≥ 1`),
 `SigScale` (`sig(ξ/C)(a) = sig ξ (a) / C^{K}` on tuples, bands disjoint), and `Split`, the identity
 `WS(ξ, γ) = C^K V · WS(ξ/C, γ₁/V) + WS(ξ, γ₂)` when every `N ≥ 1`;
 `Tail` : `‖WS(ξ, γ₂)‖ ≤ K₁ W x L^{C²−1} / V` for `|ω| ≤ W`, `|ξ| ≤ C`, `|γ| ≤ d_C` (DCMoment and BandSum).
* (3) `BrunCall` : Pollack's bound at `X = 2𝔞x + |ν|`, `y = X − (𝔞x + ν)`, `β = 1/4`, `k = 1`, carried back to
 `∑_{n ∈ S} F(𝔞n + ν)` for any `S ⊆ (x, 2x]` that avoids the classes `E_p` (`E_p = ∅` for `p > x`);
 `BrunPP` : the integers of `(x, 2x]` that are not prime contribute `≤ C x/L` with the weight `Λ`;
 `BrunLambda`, `BrunLw` : the second and third bounds of lem:brun, each with its own constant.

Roots (four counted targets): `Trunc.DCClass ⇐ PrimePow, DivBound`; `Trunc.Main1 ⇐ Split, Tail`;
`Trunc.Main2 ⇐ Split, Tail, CZLog`; `Trunc.MainBrun ⇐ BrunCall, BrunLambda, BrunLw`.
-/

namespace TruncPlan

open Dirty EngineEnd Finset

/-- `γ₁ = γ · 1_{h ≥ 1} · 1_{|γ(h)| ≤ V}` (line 315). -/
noncomputable def gLow (V : ℝ) (γ : ℕ → ℂ) (h : ℕ) : ℂ := if 0 < h ∧ ‖γ h‖ ≤ V then γ h else 0

/-- `γ₂ = γ · 1_{h ≥ 1} · 1_{|γ(h)| > V}`. -/
noncomputable def gHigh (V : ℝ) (γ : ℕ → ℂ) (h : ℕ) : ℂ := if 0 < h ∧ V < ‖γ h‖ then γ h else 0

/-- `∑_{⌊x⌋ < n ≤ ⌊2x⌋} ω(n) 𝔉(𝔞n + ν)`, `𝔉 = TypeI.Fb X (sig ξ) γ`. -/
noncomputable def WS (X : Data) (ω ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) : ℂ :=
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ω n * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)

/-! ### Step (1): the divisor functions `d_C` -/

/-- (1a) `d_C(p^j) = binom(j+C-1, C-1) ≤ C^j`. -/
def PrimePow : Prop :=
  ∀ C p j : ℕ, 1 ≤ C → p.Prime → TypeI.tau C (p ^ j) ≤ C ^ j

/-- (1b) `d_C(n)^2 ≤ d_{C^2}(n)` for every `C` and every `n` (both sides `0` at `n = 0`). -/
def SqLe : Prop :=
  ∀ C n : ℕ, TypeI.tau C n ^ 2 ≤ TypeI.tau (C ^ 2) n

/-- (1d), first half: `d_C(n) ≤ d(n)^{C-1}`, `d(n) = #divisors n`. -/
def TauLePow : Prop :=
  ∀ C n : ℕ, 1 ≤ C → TypeI.tau C n ≤ n.divisors.card ^ (C - 1)

/-- (1d), second half: the divisor bound `d(n) ≤ A(ε) n^ε` for `n ≥ 1`. -/
def Div2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ A * (n : ℝ) ^ ε

/-- (1d) `d_C(n) ≤ A(ε) n^ε` for `n ≥ 1`, `A` depending on `C` and `ε`. -/
def DivBound : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
    (TypeI.tau C n : ℝ) ≤ A * (n : ℝ) ^ ε

/-! ### Step (2): the Mertens consequences -/

/-- The band sums are bounded (used at line 317: `∑_{a ∈ A_T} 1/a = ∏_i V_i ≪ 1`): for `c ≥ 1` and a band
`P_i` of the shape of `Cof.CofBody` with `w_i ≥ log 2`, `V_i = ∑_{p ∈ P_i} 1/p ≤ log c + D/w_i`, `D` absolute.
For such a band `V_i = Band.Vsum c w_i`, and the mertens pack gives `|Band.Vsum c w − log c| ≤ C/w`
(`(MertensV3.Transfer.partialSummation corePins vsumPins).2.2` applied to `MertensV3.First`). -/
def BandSum : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (c : ℝ) (X : Data) (i : Fin X.K), 1 ≤ c →
    X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) →
    Real.log 2 ≤ X.w i → Vb X i ≤ Real.log c + D / X.w i

/-- `∑_{p ≤ y} 1/p = log log y + O(1)` for `y ≥ 2`, both directions. -/
def RecipAbs : Prop :=
  ∃ D : ℝ, ∀ y : ℝ, 2 ≤ y →
    |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D

/-- `cZ w = ∏_{p ≤ w} p/(p−1) ≤ exp(1 + ∑_{p ≤ w} 1/p)` for every real `w`
(`log(p/(p−1)) ≤ 1/p + 1/(p(p−1))`, `∑_{p} 1/(p(p−1)) ≤ 1`). -/
def CZExp : Prop :=
  ∀ w : ℝ, Rough.cZ w ≤ Real.exp (1 + ∑ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))

/-- `cZ w ≪ log w`, in the form used for `w ≤ Z = exp(L^{1−κ}) ≤ e^L`: `cZ w ≤ D L` for `L ≥ 1`, `w ≤ e^L`. -/
def CZLog : Prop :=
  ∃ D : ℝ, ∀ L w : ℝ, 1 ≤ L → w ≤ Real.exp L → Rough.cZ w ≤ D * L

/-! ### Step (4): the reduction of lem:trunc -/

/-- `γ` replaced by `γ 1_{h ≥ 1} = γ₁ + γ₂` leaves `𝔉(N)` unchanged for `N ≥ 1` (every `N/a` with `a ∣ N` is
`≥ 1`), for every `ξ` and every real `V`. -/
def FbSplit : Prop :=
  ∀ (X : Data) (ξ γ : ℕ → ℂ) (V : ℝ) (N : ℕ), 1 ≤ N →
    TypeI.Fb X ξ γ N = TypeI.Fb X ξ (gLow V γ) N + TypeI.Fb X ξ (gHigh V γ) N

/-- On tuples, `sig (ξ/C) a = sig ξ a / C^K` when the bands are pairwise disjoint (the `K` primes of a tuple
are then distinct, so `sig σ (av a) = ∏_i σ(a_i)`). Every complex `C` (both sides agree at `C = 0`). -/
def SigScale : Prop :=
  ∀ (X : Data) (σ : ℕ → ℂ) (C : ℂ), (∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j)) →
    ∀ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
      sig (fun p => σ p / C) (TypeI.av a) = sig σ (TypeI.av a) / C ^ X.K

/-- The reduction of step (4), exact: if every `N = 𝔞n + ν` (`⌊x⌋ < n ≤ ⌊2x⌋`) is positive and the bands are
disjoint, then `WS(ξ, γ) = C^K V · WS(ξ/C, γ₁/V) + WS(ξ, γ₂)` for every weight `ω`, `C ≥ 1`, `V > 0`. -/
def Split : Prop :=
  ∀ (X : Data) (ω ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (C : ℕ) (V : ℝ),
    (∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j)) → 1 ≤ C → 0 < V →
    (∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, 0 < (fa : ℤ) * (n : ℤ) + ν) →
    WS X ω ξ γ fa ν x =
      (C : ℂ) ^ X.K * (V : ℂ) *
          WS X ω (fun p => ξ p / (C : ℂ)) (fun h => gLow V γ h / (V : ℂ)) fa ν x +
        WS X ω ξ (gHigh V γ) fa ν x

/-- The `γ₂` part (lines 316-318): for bands of the shape of `Cof.CofBody` with every `w_i ≥ log 2`, `|ξ| ≤ C`,
`|γ(h)| ≤ d_C(h)` (`h ≥ 1`) and `|ω| ≤ W` on `(x, 2x]`, `‖WS(ξ, γ₂)‖ ≤ K₁ W x L^{C²−1} / V` for every `V > 0`,
`K₁` depending on `C, c, 𝔞, K, ν` only. (`|γ₂| ≤ d_C²/V`, `∑_{h ≤ H} d_C(h)² ≤ H(1+log H)^{C²−1}`,
`∑_a 1/a = ∏_i V_i ≤ (log c + D/log 2)^K`.) -/
def Tail : Prop :=
  ∀ (C : ℕ) (c : ℝ) (fa K0 : ℕ) (ν : ℤ), 1 ≤ C → 1 ≤ c → 1 ≤ fa →
    ∃ K1 x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      ∀ (X : Data) (_ : X.K = K0) (ξ γ ω : ℕ → ℂ) (V W : ℝ),
        (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
        (∀ i : Fin X.K, Real.log 2 ≤ X.w i) →
        (∀ p : ℕ, ‖ξ p‖ ≤ (C : ℝ)) → (∀ h : ℕ, 0 < h → ‖γ h‖ ≤ (TypeI.tau C h : ℝ)) →
        0 < V → 0 ≤ W → (∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ‖ω n‖ ≤ W) →
        ‖WS X ω ξ (gHigh V γ) fa ν x‖ ≤ K1 * W * x * Real.log x ^ (C ^ 2 - 1) / V

/-! ### Step (3): lem:brun from Pollack's Theorem 1.1 -/

/-- Pollack's bound (`Trunc.Pollack11`, `β = 1/4`, `k = 1`, at `X = 2𝔞x + |ν|`, `y = X − (𝔞x + ν)`) carried back to
`(x, 2x]`: for every `S ⊆ (x, 2x]` whose values `N = 𝔞n + ν` avoid every class of `E_p` (`p ≤ x`), with `E_p` a set
of at most one nonzero residue for every prime `p` and `E_p = ∅` for `p > x`,
`∑_{n ∈ S} F(N) ≤ C (x/L) exp(∑_{p ≤ x} (F(p) − |E_p|)/p)`. `C` depends on `A₁, A₂, 𝔞` only. -/
def BrunCall : Prop :=
  Trunc.Pollack11 →
  ∀ (A1 : ℝ) (A2 : ℝ → ℝ) (fa : ℕ) (ν : ℤ), 0 < A1 → (∀ ε : ℝ, 0 < ε → 0 < A2 ε) → 1 ≤ fa →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (F : ℕ → ℝ) (E : ℕ → Finset ℕ) (S : Finset ℕ), Trunc.PClass A1 A2 F →
        (∀ p : ℕ, p.Prime → E p ⊆ Finset.Ioo 0 p ∧ (E p).card ≤ 1) →
        (∀ p : ℕ, p.Prime → x < (p : ℝ) → E p = ∅) →
        S ⊆ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ →
        (∀ n ∈ S, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → ((fa : ℤ) * (n : ℤ) + ν).toNat % p ∉ E p) →
        ∑ n ∈ S, Trunc.atR F ((fa : ℤ) * (n : ℤ) + ν) ≤
          C * (x / Real.log x) *
            Real.exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (F p - ((E p).card : ℝ)) / (p : ℝ))

/-- The integers of `(x, 2x]` that are not prime (`Λ ≠ 0` only on the prime powers `p^k`, `k ≥ 2`, at most
`√(2x) log₂(2x)` of them) contribute `≤ C x/L` to the sum with the weight `Λ(n)` (`F(N) ≤ A₂(1/4) N^{1/4}`). -/
def BrunPP : Prop :=
  ∀ (A1 : ℝ) (A2 : ℝ → ℝ) (fa : ℕ) (ν : ℤ), 1 ≤ fa →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ F : ℕ → ℝ, Trunc.PClass A1 A2 F →
      ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n * Trunc.atR F ((fa : ℤ) * (n : ℤ) + ν) ≤
        C * (x / Real.log x)

/-- The second bound of lem:brun (weight `Λ(n)`, `ν ≠ 0`), with its own constant and threshold. -/
def BrunLambda : Prop :=
  Trunc.Pollack11 →
  ∀ (A1 : ℝ) (A2 : ℝ → ℝ) (fa : ℕ) (ν : ℤ), 0 < A1 → (∀ ε : ℝ, 0 < ε → 0 < A2 ε) → 1 ≤ fa → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ F : ℕ → ℝ, Trunc.PClass A1 A2 F →
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ArithmeticFunction.vonMangoldt n * Trunc.atR F ((fa : ℤ) * (n : ℤ) + ν) ≤
        C * (x / Real.log x) * Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ))

/-- The third bound of lem:brun (weight `Λ_w(n) = cZ(w) R_w(n)`, `ν ≠ 0`, `3 ≤ w ≤ x`), with its own constant and
threshold, uniform in `w`. -/
def BrunLw : Prop :=
  Trunc.Pollack11 →
  ∀ (A1 : ℝ) (A2 : ℝ → ℝ) (fa : ℕ) (ν : ℤ), 0 < A1 → (∀ ε : ℝ, 0 < ε → 0 < A2 ε) → 1 ≤ fa → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (F : ℕ → ℝ) (w : ℝ), Trunc.PClass A1 A2 F → 3 ≤ w → w ≤ x →
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, Cof2.Lw w n * Trunc.atR F ((fa : ℤ) * (n : ℤ) + ν) ≤
        C * (x / Real.log x) * Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ))

/-- Pins of the new definitions: `gLow`, `gHigh` kill `h = 0` and split `γ` at `|γ| = V` (the boundary goes to
`gLow`); `WS` with the weight `g` and with the weight `Λ − Λ_w` is the sum of `Body1` and of `Body2`. -/
def PlanPins : Prop :=
  (∀ (V : ℝ) (γ : ℕ → ℂ), gLow V γ 0 = 0 ∧ gHigh V γ 0 = 0) ∧
  gLow 2 (fun _ => (2 : ℂ)) 5 = 2 ∧ gHigh 2 (fun _ => (2 : ℂ)) 5 = 0 ∧
  gLow 1 (fun _ => (2 : ℂ)) 5 = 0 ∧ gHigh 1 (fun _ => (2 : ℂ)) 5 = 2 ∧
  (∀ (V : ℝ) (γ : ℕ → ℂ) (h : ℕ), 0 < h → gLow V γ h + gHigh V γ h = γ h) ∧
  (∀ (X : Data) (g ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ),
    WS X g ξ γ fa ν x =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, g n * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) ∧
  (∀ (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x w : ℝ),
    WS X (fun n => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ξ γ fa ν x =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat))

end TruncPlan
