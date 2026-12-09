import TitchDefs

/-!
# Plan file for DkRes (the one plan file of the stage; it imports `TitchDefs` only)

Statements only, no proofs. Each `def ... : Prop` below is one node. The required intermediates of the goal are
(T1) `SomePoly`, (T2) `CoeffId`, (T4)(i) `TwistOne`, (T4)(ii) `TwistSum`, (L1)-(L3) `DiscBound` and (L5)
`CoeffBound`; (T3) is `Titch.DkSumBody`, frozen in `TitchDefs` and not restated here. The other statements are
seams: `MellinBound` and `LaurentMatch` split (T2); `Hyperbola`, `LogSum` and `PartialSum` are the three tools of
the induction for (T1); `ConvSwap` is (T4)(iii) and `SmallTail` is the part `m > X` of (T4)(iv); `DerivBound` is
Cauchy's estimate (L4); `SmallW` is (L7), moved from the polynomials to their coefficients.

How they combine (the three root proofs):
* `Titch.DkSumBody` from `SomePoly` and `CoeffId`;
* `Titch.MainTwist` from `Titch.DkSumBody`, `TwistOne`, `TwistSum`, `ConvSwap`, `SmallTail`;
* `Titch.MainTail` from `CoeffBound` and `SmallW` (with (L6) done in the root).
Below them: `CoeffId` from `MellinBound` and `LaurentMatch`; `CoeffBound` from `DiscBound`, `DerivBound` and the
Leibniz rule; `SomePoly` by induction on `k` with `Hyperbola`, `LogSum` and `PartialSum`.

Notation: `D_k(Y) = ∑_{1 ≤ N ≤ Y} d_k(N)`; `P = ResPoly k (fun _ => 1)`; `g_m = resCoeff k (fun _ => 1) m`, the
`m`-th Taylor coefficient of `ζ1(s)^k/s` at `1`. All constants are named by an `∃` placed right after the
variables they may depend on.
-/

namespace TitchPlan

open Finset Titch

/-- `D_k(Y) = Y ∑_{j ≤ k} c_j (log Y)^j + O(Y^{1−1/k} (1 + log Y)^k)`, with constant `K`, for every real `Y ≥ 1`. -/
def PolyApprox (k : ℕ) (c : ℕ → ℂ) (K : ℝ) : Prop :=
  ∀ Y : ℝ, 1 ≤ Y →
    ‖∑ N ∈ Icc 1 ⌊Y⌋₊, dk k N - (Y : ℂ) * ∑ j ∈ range (k + 1), c j * ((Real.log Y : ℝ) : ℂ) ^ j‖ ≤
      K * Y ^ (1 - 1 / (k : ℝ)) * (1 + Real.log Y) ^ k

/-! ## TWIST -/

/-- (T1) Some polynomial: for every `k ≥ 1` there are `c_0, …, c_k` (only `c 0, …, c k` are read) and `K` with
`|D_k(Y) − Y ∑_{j ≤ k} c_j (log Y)^j| ≤ K Y^{1−1/k} (1 + log Y)^k` for all `Y ≥ 1`. -/
def SomePoly : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ (c : ℕ → ℂ) (K : ℝ), PolyApprox k c K

/-- (T2) The polynomial is the residue: whenever `c, K` satisfy the bound of (T1), `c_k = 0` and
`c_j j! = g_{k−1−j}` for `j < k`. -/
def CoeffId : Prop :=
  ∀ (k : ℕ) (c : ℕ → ℂ) (K : ℝ), 1 ≤ k → PolyApprox k c K →
    c k = 0 ∧ ∀ j < k, c j * (j.factorial : ℂ) = resCoeff k (fun _ => 1) (k - 1 - j)

/-- (T2), Mellin side: under the bound of (T1), `ζ(σ)^k/σ − ∑_{j ≤ k} c_j j!/(σ−1)^{j+1}` (the integral of
`E(t) t^{−σ−1}` over `t > 1`) is bounded for real `σ ∈ (1, 2]`. -/
def MellinBound : Prop :=
  ∀ (k : ℕ) (c : ℕ → ℂ) (K : ℝ), 1 ≤ k → PolyApprox k c K →
    ∃ B : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      ‖riemannZeta (σ : ℂ) ^ k / (σ : ℂ) -
          ∑ j ∈ range (k + 1), c j * (j.factorial : ℂ) / ((σ : ℂ) - 1) ^ (j + 1)‖ ≤ B

/-- (T2), Laurent side: if `ζ(σ)^k/σ − ∑_{j ≤ k} c_j j!/(σ−1)^{j+1}` is bounded on `(1, 2]`, then `c_k = 0` and
`c_j j! = g_{k−1−j}` for `j < k` (because `ζ(σ)^k/σ = ζ1(σ)^k/σ · (σ−1)^{−k}` with `ζ1^k/s` analytic at `1`). -/
def LaurentMatch : Prop :=
  ∀ (k : ℕ) (c : ℕ → ℂ), 1 ≤ k →
    (∃ B : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      ‖riemannZeta (σ : ℂ) ^ k / (σ : ℂ) -
          ∑ j ∈ range (k + 1), c j * (j.factorial : ℂ) / ((σ : ℂ) - 1) ^ (j + 1)‖ ≤ B) →
    c k = 0 ∧ ∀ j < k, c j * (j.factorial : ℂ) = resCoeff k (fun _ => 1) (k - 1 - j)

/-- The hyperbola identity, for any `f` and real `U, V > 0`:
`∑_{N ≤ UV} ∑_{d ∣ N} f(d) = ∑_{a ≤ U} f(a) ⌊UV/a⌋ + ∑_{b ≤ V} F(UV/b) − F(U) ⌊V⌋`, `F(x) = ∑_{1 ≤ a ≤ x} f(a)`. -/
def Hyperbola : Prop :=
  ∀ (f : ℕ → ℂ) (U V : ℝ), 0 < U → 0 < V →
    ∑ N ∈ Icc 1 ⌊U * V⌋₊, (∑ d ∈ N.divisors, f d) =
      ∑ a ∈ Icc 1 ⌊U⌋₊, f a * ((⌊U * V / a⌋₊ : ℕ) : ℂ) +
        ∑ b ∈ Icc 1 ⌊V⌋₊, (∑ a ∈ Icc 1 ⌊U * V / b⌋₊, f a) -
          (∑ a ∈ Icc 1 ⌊U⌋₊, f a) * ((⌊V⌋₊ : ℕ) : ℂ)

/-- `∑_{1 ≤ b ≤ V} (log b)^j / b = (log V)^{j+1}/(j+1) + γ_j + O((1 + log V)^j / V)` for real `V ≥ 1`. -/
def LogSum : Prop :=
  ∀ j : ℕ, ∃ γ C : ℝ, ∀ V : ℝ, 1 ≤ V →
    |∑ b ∈ Icc 1 ⌊V⌋₊, Real.log b ^ j / b - Real.log V ^ (j + 1) / (j + 1) - γ| ≤
      C * (1 + Real.log V) ^ j / V

/-- Partial summation: if `∑_{N ≤ Y} f(N) = Y ∑_{j ≤ n} c_j (log Y)^j + O(Y^{1−θ} (1 + log Y)^n)` for `Y ≥ 1`
(`θ > 0`), then `∑_{a ≤ U} f(a)/a` is a polynomial of degree `≤ n + 1` in `log U` (its constant term holds the
convergent integral of `E(t)/t²`) up to `O(U^{−θ} (1 + log U)^n)` for `U ≥ 1`. -/
def PartialSum : Prop :=
  ∀ (n : ℕ) (θ : ℝ) (f c : ℕ → ℂ) (K : ℝ), 0 < θ →
    (∀ Y : ℝ, 1 ≤ Y →
      ‖∑ N ∈ Icc 1 ⌊Y⌋₊, f N - (Y : ℂ) * ∑ j ∈ range (n + 1), c j * ((Real.log Y : ℝ) : ℂ) ^ j‖ ≤
        K * Y ^ (1 - θ) * (1 + Real.log Y) ^ n) →
    ∃ (b : ℕ → ℂ) (C : ℝ), ∀ U : ℝ, 1 ≤ U →
      ‖∑ a ∈ Icc 1 ⌊U⌋₊, f a / (a : ℂ) - ∑ j ∈ range (n + 2), b j * ((Real.log U : ℝ) : ℂ) ^ j‖ ≤
        C * U ^ (-θ) * (1 + Real.log U) ^ n

/-- (T4)(i) For `m ≥ 1`: `ResPoly k (s ↦ m^{−s}) T = (1/m) P(T − log m)`. -/
def TwistOne : Prop :=
  ∀ (k m : ℕ) (T : ℝ), 1 ≤ m →
    ResPoly k (fun s => (m : ℂ) ^ (-s)) T = 1 / (m : ℂ) * ResPoly k (fun _ => 1) (T - Real.log m)

/-- (T4)(ii) If `∑_m |u(m)| m^{−1/2}` converges, the terms `u(m) ResPoly k (s ↦ m^{−s}) T` are summable and
`ResPoly k (LSeries u) T` is their sum. (The term `m = 0` is `0`: `s ↦ ζ1(s)^k 0^{−s}/s` is identically `0`.) -/
def TwistSum : Prop :=
  ∀ (k : ℕ) (u : ℕ → ℂ) (T : ℝ),
    Summable (fun m : ℕ => ‖u m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ))) →
      Summable (fun m : ℕ => u m * ResPoly k (fun s => (m : ℂ) ^ (-s)) T) ∧
        ResPoly k (LSeries u) T = ∑' m : ℕ, u m * ResPoly k (fun s => (m : ℂ) ^ (-s)) T

/-- (T4)(iii) `∑_{N ≤ X} (d_k * u)(N) = ∑_{m ≤ X} u(m) D_k(X/m)`, for every real `X`. -/
def ConvSwap : Prop :=
  ∀ (k : ℕ) (u : ℕ → ℂ) (X : ℝ),
    ∑ N ∈ Icc 1 ⌊X⌋₊, (∑ d ∈ N.divisors, dk k d * u (N / d)) =
      ∑ m ∈ Icc 1 ⌊X⌋₊, u m * ∑ n ∈ Icc 1 ⌊X / (m : ℝ)⌋₊, dk k n

/-- (T4)(iv), the part `m > X`: `|y P(log y)| ≤ C y^{1/2}` for `0 < y ≤ 1`. -/
def SmallTail : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ y : ℝ, 0 < y → y ≤ 1 →
    ‖(y : ℂ) * ResPoly k (fun _ => 1) (Real.log y)‖ ≤ C * y ^ (1 / 2 : ℝ)

/-! ## TAIL -/

/-- (L1)-(L3) For `w ≥ W0` and `|s − 1| ≤ 1/log w`: `|A^{(w)}_{k,h}(s) − A_{k,h}(s)| ≤ C/w`; `W0` and `C` depend on
`k` and `h` only. -/
def DiscBound : Prop :=
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ W0 C : ℝ, ∀ (w : ℝ) (s : ℂ), W0 ≤ w →
    ‖s - 1‖ ≤ 1 / Real.log w → ‖Aw k h w s - A k h s‖ ≤ C / w

/-- (L4) Cauchy's estimate on the circle `|s − 1| = 1/log w`: for `w ≥ W0` and every `n`,
`|(d/ds)^n (A^{(w)} − A)(1)| ≤ n! C (log w)^n / w`; `W0` and `C` depend on `k` and `h` only. -/
def DerivBound : Prop :=
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ W0 C : ℝ, ∀ (w : ℝ) (n : ℕ), W0 ≤ w →
    ‖iteratedDeriv n (fun s => Aw k h w s - A k h s) 1‖ ≤ (n.factorial : ℝ) * C * Real.log w ^ n / w

/-- (L5) For `w ≥ W0` and `m < k`: `|resCoeff k A^{(w)} m − resCoeff k A m| ≤ C (log w)^{k−1}/w`; `W0` and `C`
depend on `k` and `h` only. -/
def CoeffBound : Prop :=
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ W0 C : ℝ, ∀ (w : ℝ) (m : ℕ), W0 ≤ w → m < k →
    ‖resCoeff k (Aw k h w) m - resCoeff k (A k h) m‖ ≤ C * Real.log w ^ (k - 1) / w

/-- (L7), for the coefficients: for every bound `W1`, the same inequality holds on `2 ≤ w ≤ W1` with a constant
depending on `k`, `h` and `W1` (`A^{(w)}` depends on `⌊w⌋` only, and `(log w)^{k−1}/w ≥ (log 2)^{k−1}/W1`). -/
def SmallW : Prop :=
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∀ W1 : ℝ, ∃ C : ℝ, ∀ (w : ℝ) (m : ℕ), 2 ≤ w → w ≤ W1 → m < k →
    ‖resCoeff k (Aw k h w) m - resCoeff k (A k h) m‖ ≤ C * Real.log w ^ (k - 1) / w

end TitchPlan
