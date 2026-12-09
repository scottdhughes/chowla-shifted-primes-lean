import ParDefs

/-!
# ParPlan: the frozen plan statements of Parity (statements only)

Imports by name the frozen `ParDefs` (sha256 a837848f15a3e2a4...). No new definitions, no proofs:
every declaration below is a closed `def ... : Prop`. `L = log x`. Sums are written exactly as in
`ParDefs` / `CramerDefs` (`(Icc 1 ⌊x⌋₊).filter Nat.Prime`, `Mob.atInt`), with `fa = 1` written
`(n : ℤ) + ν` instead of `((1 : ℕ) : ℤ) * (n : ℤ) + ν`.

* `ChebUpper`, `ChebLower` : Chebyshev's bounds for `π(x) = Nat.primeCounting ⌊x⌋₊`, `x ≥ 2`.
* `MertensRecip` : `∑_{p ≤ y} 1/p ≤ log log y + C` for `y ≥ 2`.
* `MertensProd` : `∏_{p ≤ y} (1 - 1/p)⁻¹ ≤ C log y` for `y ≥ 2`.
* `CZLog` : `Rough.cZ w ≤ C log w` for `w ≥ 2`.
* `ModelBound` : step 1. From `Mob.MobBody`: for `h = μ` and `h = λ`, every fixed `B ≥ 1`, `η > 0`,
 `ν ≠ 0`: `‖∑_{n ≤ x} Λ_w(n) h(n + ν)‖ ≤ C x L^{-1/2+η}` with `w = L^B`.
* `CramerStep` : step 2. From `Par.CramerAt B0`, for every `Mob.MultD` function `h` whose model sum at
 `w = L^{max B0 1}` is `≪ x L^{-1/2+η}` for every `η > 0`, `ν ≠ 0`: the same bound for
 `∑_{p ≤ x} (log p) h(p + ν)`.
* `LogRemoval` : step 3. For every `h` with values in the unit disc, a bound `C x L^{-1/2+η}` for the
 log-weighted prime sum for all `x ≥ x0` gives a bound `C' x L^{-3/2+η}` for the unweighted one.
* `FourierInd` : step 5's exact indicator identity on `(ℤ/M)^d`, for `|a_j - b_j| < M`.
* `MultOfAdditive` : `f_t(n) = ∏_j e(t_j u_j(n) / M)` is `Mob.MultD` when `u` is `Par.Additive`.
* `AddNonVac` : non-vacuity of `Par.AddAt`: `Ω` (as `u : ℕ → Fin 1 → ℤ`) is `Par.Additive`; for every
 `B0` and `ν ≠ 0`, for all large `x` the range `L^{B0} ≤ w ≤ exp(L^{1/2})` is nonempty, and at
 `w = exp(L^{1/2})` there is `k` for which both sums of `Par.AddAt` are positive.
-/

namespace ParPlan

open Finset

/-- Chebyshev's upper bound: `π(x) ≤ C x / log x` for `x ≥ 2`. -/
def ChebUpper : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * x / Real.log x

/-- Chebyshev's lower bound: `π(x) ≥ c x / log x` for `x ≥ 2`, with `c > 0`. -/
def ChebLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x → c * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- Mertens: `∑_{p ≤ y} 1/p ≤ log log y + C` for `y ≥ 2`. -/
def MertensRecip : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log y) + C

/-- Mertens: `∏_{p ≤ y} (1 - 1/p)⁻¹ ≤ C log y` for `y ≥ 2`. -/
def MertensProd : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    ∏ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤ C * Real.log y

/-- `cZ w = ∏_{p ≤ w} p/(p-1) ≤ C log w` for `w ≥ 2`. -/
def CZLog : Prop :=
  ∃ C : ℝ, ∀ w : ℝ, 2 ≤ w → Rough.cZ w ≤ C * Real.log w

/-- Step 1: the model sum for `μ` and `λ` at `w = L^B`, from Theorem thm:mobius. -/
def ModelBound : Prop :=
  Mob.MobBody → ∀ (B η : ℝ) (ν : ℤ), 1 ≤ B → 0 < η → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw (Real.log x ^ B) n : ℝ) : ℂ) * Mob.atInt Par.mu ((n : ℤ) + ν)‖ ≤
          C * x * Real.log x ^ (-(1 / 2 : ℝ) + η) ∧
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw (Real.log x ^ B) n : ℝ) : ℂ) * Mob.atInt Par.lam ((n : ℤ) + ν)‖ ≤
          C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)

/-- Step 2: Theorem thm:cramer with `fa = 1`, `w = L^{max B0 1}`, turns a model bound into a bound for
the log-weighted prime sum. -/
def CramerStep : Prop :=
  ∀ (B0 : ℝ) (h : ℕ → ℂ), Par.CramerAt B0 → Mob.MultD h →
    (∀ (η : ℝ) (ν : ℤ), 0 < η → ν ≠ 0 → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw (Real.log x ^ max B0 1) n : ℝ) : ℂ) * Mob.atInt h ((n : ℤ) + ν)‖ ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)) →
    ∀ (η : ℝ) (ν : ℤ), 0 < η → ν ≠ 0 → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt h ((p : ℤ) + ν)‖ ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)

/-- Step 3: removing `log p`, for any `h` with values in the unit disc. -/
def LogRemoval : Prop :=
  ∀ (h : ℕ → ℂ) (ν : ℤ) (η C x0 : ℝ), (∀ n : ℕ, ‖h n‖ ≤ 1) → 0 < η →
    (∀ x : ℝ, x0 ≤ x →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt h ((p : ℤ) + ν)‖ ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)) →
    ∃ C' x0' : ℝ, ∀ x : ℝ, x0' ≤ x →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Mob.atInt h ((p : ℤ) + ν)‖ ≤
        C' * x * Real.log x ^ (-(3 / 2 : ℝ) + η)

/-- Step 5: the exact indicator identity. For `|a_j - b_j| < M` for every `j`,
`1_{a = b} = M^{-d} ∑_{t ∈ (ℤ/M)^d} e(-t·b/M) e(t·a/M)`. -/
def FourierInd : Prop :=
  ∀ (d M : ℕ) (a b : Fin d → ℤ), (∀ j : Fin d, |a j - b j| < (M : ℤ)) →
    (if a = b then (1 : ℂ) else 0) =
      ((M : ℂ) ^ d)⁻¹ * ∑ t : Fin d → Fin M,
        (∏ j : Fin d, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((t j : ℕ) : ℂ) * (b j : ℂ) / (M : ℂ)))) *
          ∏ j : Fin d, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t j : ℕ) : ℂ) * (a j : ℂ) / (M : ℂ))

/-- Step 5: `f_t(n) = ∏_j e(t_j u_j(n) / M)` is multiplicative with values in the unit disc. -/
def MultOfAdditive : Prop :=
  ∀ (d M : ℕ) (u : ℕ → Fin d → ℤ) (t : Fin d → Fin M), Par.Additive u →
    Mob.MultD (fun n : ℕ => ∏ j : Fin d,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t j : ℕ) : ℂ) * (u n j : ℂ) / (M : ℂ)))

/-- Non-vacuity of `Par.AddAt`, with `u = Ω` (`d = 1`). -/
def AddNonVac : Prop :=
  Par.Additive (fun n : ℕ => fun _ : Fin 1 => (ArithmeticFunction.cardFactors n : ℤ)) ∧
  ∀ (B0 : ℝ) (ν : ℤ), ν ≠ 0 → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    Real.log x ^ B0 ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) ∧
    ∃ k : Fin 1 → ℤ,
      0 < ∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ 0 < (p : ℤ) + ν ∧
            (fun n : ℕ => fun _ : Fin 1 => (ArithmeticFunction.cardFactors n : ℤ)) ((p : ℤ) + ν).toNat = k),
          Real.log (p : ℝ) ∧
      0 < ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν ∧
            (fun n : ℕ => fun _ : Fin 1 => (ArithmeticFunction.cardFactors n : ℤ)) ((n : ℤ) + ν).toNat = k),
          Cof2.Lw (Real.exp (Real.log x ^ (1 / 2 : ℝ))) n

end ParPlan
