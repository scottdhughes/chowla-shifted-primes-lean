import Cof2Defs

/-!
# Frozen definitions for Trunc (the paper: Lemma lem:trunc, lines 310-320; Pollack's bound
(eq:pollack), lines 322-326; Lemma lem:brun, lines 328-338; the growth claim of line 341)

Imports by name the frozen `Cof2Defs` (`Cof2.Lw`, `Cof2.Cof2Body`), and through it `CofDefs` (`Cof.CofBody`,
`Cof.MobType`), `TypeIDefs` (`TypeI.Fb`, `TypeI.tau`), `RoughDefs` and `MsDefs`. Only definitions; no proofs.
`L = log x`, `Z = exp(L^{1-κ})`. `d_C` is `TypeI.tau C` (the `C`-fold divisor function `ζ^C`, line 100).

* `MultNN F` : `F : ℕ → ℝ` is nonnegative and multiplicative in the usual sense (line 64): `F 1 = 1`,
 `F (m n) = F m · F n` for coprime `m, n`, `F ≥ 0`.
* `PClass A1 A2 F` : `F` lies in Pollack's class `𝓜` with the constants `A₁` and `A₂(ε)` ([Pollack, §1, (I) and
 (II)]; line 322): `F` nonnegative multiplicative, `F(p^j) ≤ A₁^j` for every prime power (`j ≥ 1`), and
 `F(n) ≤ A₂(ε) n^ε` for every `ε > 0` and `n ≥ 1`.
* `Pollack11` : a NAMED INPUT. [P. Pollack, Nonnegative multiplicative functions on sifted sets, and the square
 roots of −1 modulo shifted primes, Glasgow Math. J. 62 (2020) 187-199, Theorem 1.1], which the paper quotes as
 (eq:pollack), line 322. Let `F ∈ 𝓜`, `0 < β < 1/2`, `k` a nonnegative integer; for each prime `p ≤ x` let
 `E_p` be a union of `ν(p) ≤ k` nonzero residue classes modulo `p` (here: a set of residues in `{1, …, p−1}`,
 `ν(p)` its cardinality), and let `S` be the set of positive integers lying in no `E_p`. If `x` is large then
 `∑_{x−y<n≤x, n∈S} F(n) ≪ y/log x · exp(∑_{p≤x} (F(p) − ν(p))/p)` for all `x^β < y ≤ x`, the constant and the
 threshold depending only on `β, k, A₁` and the function `A₂`. ORDER: `β, k, A₁, A₂` come first, then the
 constant and the threshold, then `x, F, E, y`.
* `atR F m` : the value of `F : ℕ → ℝ` at the integer `m`, and `0` when `m ≤ 0` (line 64).
* `BrunBody` : Lemma lem:brun (lines 328-334). For `F` as in (eq:pollack) (constants `A₁, A₂`) and fixed integers
 `𝔞 ≥ 1` and `ν`, for `x` large and `3 ≤ w ≤ x`: `∑_{x<n≤2x} F(𝔞n+ν) ≪ x/L · exp(∑_{q≤x} F(q)/q)`; if `ν ≠ 0`
 the same bound holds with the weight `Λ(n)`, and with the weight `Λ_w(n)`, inserted. The constants depend only
 on `A₁, A₂, 𝔞, ν` (in particular not on `F` or `w`).
* `Body1`, `Body2` : Lemma lem:trunc (lines 310-312): for a fixed integer `C ≥ 1`, the first and second bounds of
 (eq:cofactorg) hold with the uniformity of `Cof.CofBody` and `Cof2.Cof2Body`, for all `ξ` with `|ξ(p)| ≤ C`
 (`ξ(a) = sig ξ a = ∏_{p∣a} ξ(p)` on `A_T`) and all `γ` with `|γ| ≤ d_C`. `γ` is a function on the positive
 integers (line 235), so the bound is required for `h ≥ 1` only; `γ 0` is never evaluated in the sums (for
 `x < n` and `x` large, `𝔞n + ν > 0`, and every `N/a` with `a ∣ N`, `N > 0`, is positive). ORDER: `C` first;
 in `Body2`, `B` comes after `C` and `A` (it depends on both), as in the proof (accuracy `A + M`,
 `M = A + C² + 1`).
* `DCClass` : the claim of line 341 that `F 1_{(·,Π)=1}` has growth constants depending only on `C`: for every
 integer `C ≥ 1` there are `A₁ > 0` and `A₂` such that every nonnegative multiplicative `F ≤ d_C` (on `n ≥ 1`)
 lies in `PClass A₁ A₂`.
* `DCMoment` : `∑_{h ≤ M} d_C(h)² ≤ M (1 + log M)^{C²−1}` (used at line 317 and line 341).
* `TruncPins`, `Gen1`, `Gen2` : pins. Values of `d_C`, of `atR`, and `F = 1` in `PClass 1 1`; `Gen1`, `Gen2`:
 the case `C = 1` of `Body1`, `Body2` gives back `Cof.CofBody`, `Cof2.Cof2Body`.
* Targets: `Main1 := Cof.CofBody → Body1`, `Main2 := Cof2.Cof2Body → Body2`, `MainBrun := Pollack11 → BrunBody`,
 and `DCClass`.
-/

namespace Trunc

open Dirty EngineEnd Finset

/-- Nonnegative and multiplicative in the usual sense (line 64). -/
def MultNN (F : ℕ → ℝ) : Prop :=
  F 1 = 1 ∧ (∀ m n : ℕ, Nat.Coprime m n → F (m * n) = F m * F n) ∧ ∀ n : ℕ, 0 ≤ F n

/-- Pollack's class `𝓜` with the constants `A₁`, `A₂(ε)` ([Pollack, §1, (I), (II)]; line 322). -/
def PClass (A1 : ℝ) (A2 : ℝ → ℝ) (F : ℕ → ℝ) : Prop :=
  MultNN F ∧ (∀ p j : ℕ, p.Prime → 1 ≤ j → F (p ^ j) ≤ A1 ^ j) ∧
    ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → F n ≤ A2 ε * (n : ℝ) ^ ε

/-- NAMED INPUT: [Pollack, Glasgow Math. J. 62 (2020), Theorem 1.1] (eq:pollack, line 322). -/
def Pollack11 : Prop :=
  ∀ (β : ℝ) (k : ℕ) (A1 : ℝ) (A2 : ℝ → ℝ), 0 < β → β < 1 / 2 → 0 < A1 → (∀ ε : ℝ, 0 < ε → 0 < A2 ε) →
    ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ (F : ℕ → ℝ) (E : ℕ → Finset ℕ), PClass A1 A2 F →
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → E p ⊆ Finset.Ioo 0 p ∧ (E p).card ≤ k) →
      ∀ y : ℝ, x ^ β < y → y ≤ x →
        ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x - y < (n : ℝ) ∧
            ∀ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, n % p ∉ E p), F n ≤
          C * (y / Real.log x) *
            Real.exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (F p - ((E p).card : ℝ)) / (p : ℝ))

/-- The value at an integer; `0` at nonpositive integers (line 64). -/
def atR (F : ℕ → ℝ) (m : ℤ) : ℝ := if 0 < m then F m.toNat else 0

/-- Lemma lem:brun (lines 328-334). -/
def BrunBody : Prop :=
  ∀ (A1 : ℝ) (A2 : ℝ → ℝ) (fa : ℕ) (ν : ℤ), 0 < A1 → (∀ ε : ℝ, 0 < ε → 0 < A2 ε) → 1 ≤ fa →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (F : ℕ → ℝ) (w : ℝ), PClass A1 A2 F → 3 ≤ w → w ≤ x →
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, atR F ((fa : ℤ) * (n : ℤ) + ν) ≤
          C * (x / Real.log x) * Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ))) ∧
      (ν ≠ 0 →
        (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ArithmeticFunction.vonMangoldt n * atR F ((fa : ℤ) * (n : ℤ) + ν) ≤
            C * (x / Real.log x) * Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ))) ∧
        (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, Cof2.Lw w n * atR F ((fa : ℤ) * (n : ℤ) + ν) ≤
            C * (x / Real.log x) * Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ))))

/-- Lemma lem:trunc (lines 310-312), the first bound of (eq:cofactorg). -/
def Body1 : Prop :=
  ∀ (C : ℕ) (c κ θ A : ℝ) (fa : ℕ), 1 ≤ C → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat →
      ∀ ν : ℤ, ν ≠ 0 →
        ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (_ : X.K = K0) (ξ γ g g0 : ℕ → ℂ),
            (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
              (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
            (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
            (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
            (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
            (∀ p : ℕ, ‖ξ p‖ ≤ (C : ℝ)) → (∀ h : ℕ, 0 < h → ‖γ h‖ ≤ (TypeI.tau C h : ℝ)) →
            Cof.MobType x κ g g0 →
            ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
                g n * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
              K * x * Real.log x ^ (-A)

/-- Lemma lem:trunc (lines 310-312), the second bound of (eq:cofactorg). -/
def Body2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ fa →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat →
        ∀ ν : ℤ, ν ≠ 0 →
          ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
            ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ),
              (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
              (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
              (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
              (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
              (∀ p : ℕ, ‖ξ p‖ ≤ (C : ℝ)) → (∀ h : ℕ, 0 < h → ‖γ h‖ ≤ (TypeI.tau C h : ℝ)) →
              Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
              ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
                  (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
                    TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
                K * x * Real.log x ^ (-A)

/-- Line 341: nonnegative multiplicative `F ≤ d_C` lie in Pollack's class with constants depending on `C` only. -/
def DCClass : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ (A1 : ℝ) (A2 : ℝ → ℝ), 0 < A1 ∧ (∀ ε : ℝ, 0 < ε → 0 < A2 ε) ∧
    ∀ F : ℕ → ℝ, MultNN F → (∀ n : ℕ, 1 ≤ n → F n ≤ (TypeI.tau C n : ℝ)) → PClass A1 A2 F

/-- The second moment of `d_C` (lines 317, 341). -/
def DCMoment : Prop :=
  ∀ C M : ℕ, 1 ≤ C →
    ∑ h ∈ Icc 1 M, (TypeI.tau C h : ℝ) ^ 2 ≤ (M : ℝ) * (1 + Real.log M) ^ (C ^ 2 - 1)

/-- Pins: values of `d_C` (`d_2(12) = 6`, `d_3(4) = 6`, `d_3(8) = 10`, `d_1(7) = 1`, `d_4(1) = 1`, `d_2(0) = 0`),
of `atR`, and `F = 1` in Pollack's class with `A₁ = 1`, `A₂ = 1`. -/
def TruncPins : Prop :=
  TypeI.tau 2 12 = 6 ∧ TypeI.tau 3 4 = 6 ∧ TypeI.tau 3 8 = 10 ∧ TypeI.tau 1 7 = 1 ∧ TypeI.tau 4 1 = 1 ∧
    TypeI.tau 2 0 = 0 ∧ atR (fun n : ℕ => (n : ℝ)) (-3) = 0 ∧ atR (fun n : ℕ => (n : ℝ)) 5 = 5 ∧
    PClass 1 (fun _ : ℝ => 1) (fun _ : ℕ => 1)

/-- Pin: `C = 1` in `Body1` gives back `Cof.CofBody`. -/
def Gen1 : Prop := Body1 → Cof.CofBody

/-- Pin: `C = 1` in `Body2` gives back `Cof2.Cof2Body`. -/
def Gen2 : Prop := Body2 → Cof2.Cof2Body

/-- Target: Lemma lem:trunc, first display, from the first bound of (eq:cofactorg). -/
def Main1 : Prop := Cof.CofBody → Body1

/-- Target: Lemma lem:trunc, second display, from the second bound of (eq:cofactorg). -/
def Main2 : Prop := Cof2.Cof2Body → Body2

/-- Target: Lemma lem:brun from Pollack's Theorem 1.1. -/
def MainBrun : Prop := Pollack11 → BrunBody

end Trunc
