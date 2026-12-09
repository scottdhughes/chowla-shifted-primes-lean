import Mathlib
import OmegaSDDefs

/-!
# Plan file for OmegaSD (statements only, no proofs)

Imports `Mathlib` and the frozen `OmegaSDDefs` only. Every statement is a closed `def … : Prop`.
`Ω = ArithmeticFunction.cardFactors`.

## The objects (defined ONCE here; every statement refers to these same constants)

* `conv f g n = ∑_{d e = n} f d * g e` : Dirichlet convolution of functions `ℕ → ℂ` (`conv f g 0 = 0`).
* `aw w N` : `a_w(N) = h_w(N)` for odd `N`, `0` for even `N` (so `aw w 0 = 0`).
* `bwz w z = conv (fun n => aw w n * z ^ Ω n) (dz (-z))` : `b_{w,z} = (a_w z^Ω) * d_{-z}` (route step 1).
 Since `d_z * d_{-z} = δ`, this gives `a_w z^Ω = d_z * b_{w,z}` (statement `ArithId`).
* `F1 b = ∑' m, b m / m` : the value `F(1)` of the Dirichlet series of `b` (`m = 0` term is `0`).
* `Gfun w z = F1 (bwz w z) * (Γ(1+z))⁻¹` : the function `G` of route step 4 (`1/Γ` entire).

The families of (i), (iii), (v) are the SAME objects because (i) is about `bwz w z`, (iii) is about
`Gfun w`, which is built from `F1 (bwz w z)`, and (v) is about `Gfun w α` at real `α`; the generic
statements (ii) and (iv) are instantiated in the root with `b := bwz w z`, `a := aw w`, `G := Gfun w`.

## Statements and how they are consumed (root: `OmegaSDPlanRoot.main_of`)

Required intermediates:
* (i) `Arith := ArithId ∧ ArithMaj`
* (ii) `MeanValue` (`MV717 → …`, generic in `b`)
* (iii) `Analytic` (about `Gfun w`, uniformly in `w ≥ 3`)
* (iv) `Extraction` (generic in `a` and `G`)
* (v) `Value` (about `Gfun w α` for real `α ∈ [0, R]`)
Root: `Arith → MeanValue → Analytic → Extraction → Value → OmegaSD.Main` (compiled; see the root file).

Classical pieces (each self-contained, no stage definitions except `conv`, `dz`, `dzPP`):
* for (iv): `Orth`, `ExpSeries`, `Laplace` (with `CosIneq`), `StirlingUpper`, `Taylor2`
* for (iii): `CauchyEst`, `F1Analytic` (the latter is about `bwz`)
* for (i) and (v): `BwzLocal` (about `bwz`); for (i): `DzInv`, `EulerIneq`, `MajSeries`
* for (ii): `ConvRegroup`, `LogPowDiff`
* for (v): `BinomDz`
* `PlanPin` : values that pin down `aw`, `bwz`, `F1`, `Gfun`.

Every constant is existential and is chosen after the "shape" parameters (`R`, `R1`, `σ0`, `M`, `S2`,
`CE`) and BEFORE `X`, `w`, `k`, `z` and before the functions `b`, `a`, `G` of the generic statements.
-/

namespace OmegaSDPlan

open Finset OmegaSD

/-! ## Definitions -/

/-- Dirichlet convolution of two functions `ℕ → ℂ` (the value at `0` is `0`). -/
noncomputable def conv (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2

/-- `a_w(N) = h_w(N)` for odd `N` and `0` for even `N` (in particular `aw w 0 = 0`). -/
noncomputable def aw (w : ℝ) (N : ℕ) : ℂ :=
  if Odd N then ((hw w N : ℝ) : ℂ) else 0

/-- `b_{w,z} = (a_w z^Ω) * d_{-z}` (Dirichlet convolution). -/
noncomputable def bwz (w : ℝ) (z : ℂ) : ℕ → ℂ :=
  conv (fun n => aw w n * z ^ ArithmeticFunction.cardFactors n) (dz (-z))

/-- `F_1(b) = ∑_{m ≥ 1} b(m) / m` (the `m = 0` term is `b 0 / 0 = 0` in Lean). -/
noncomputable def F1 (b : ℕ → ℂ) : ℂ :=
  ∑' m : ℕ, b m / (m : ℂ)

/-- `G_w(z) = F_1(b_{w,z}) / Γ(1 + z)`, written with `(Γ(1+z))⁻¹` (entire). -/
noncomputable def Gfun (w : ℝ) (z : ℂ) : ℂ :=
  F1 (bwz w z) * (Complex.Gamma (1 + z))⁻¹

/-! ## Pins for the plan's own definitions -/

/-- PIN (plan definitions): `aw 5 9 = 2`, `aw 5 8 = 0`, `b_{w,z}(1) = 1`, `b_{w,z}(2) = -z`,
`b_{3,z}(3) = z`, `b_{5,z}(5) = z/3` (`= z/(q-2)` for `q = 5 ≤ w`), `b_{4,z}(5) = 0` (`q = 5 > w`),
`b_{w,z}(4) = z(z-1)/2` (`= d_{-z}(4)`), and `G_w(0) = 1` (so `F_1(b_{w,0}) = 1`). -/
def PlanPin : Prop :=
  aw 5 9 = 2 ∧ aw 5 8 = 0 ∧
  (∀ (w : ℝ) (z : ℂ), bwz w z 1 = 1) ∧
  (∀ (w : ℝ) (z : ℂ), bwz w z 2 = -z) ∧
  (∀ z : ℂ, bwz 3 z 3 = z) ∧
  (∀ z : ℂ, bwz 5 z 5 = z / 3) ∧
  (∀ z : ℂ, bwz 4 z 5 = 0) ∧
  (∀ (w : ℝ) (z : ℂ), bwz w z 4 = z * (z - 1) / 2) ∧
  (∀ w : ℝ, Gfun w 0 = 1)

/-! ## (i) The arithmetic: route steps (1)-(2) -/

/-- (i-0) SHARED by (i) and (v): `b_{w,z}` is multiplicative, `b(2^j) = d_{-z}(2^j)`, and for an odd prime
`q`: `b(q^j) = ∑_{i ≤ j} h(q^i) z^i d_{-z}(q^{j-i})` with `h(q^0) = 1` and `h(q^i) = (q-1)/(q-2)` (`q ≤ w`)
or `1` (`q > w`) for `i ≥ 1`; in particular `b(q) = z/(q-2)` for `q ≤ w` and `b(q) = 0` for `q > w`.
Cost ~250-400 lines (top-level audit's `dz_mul`, `dz_prime_pow`; `ArithmeticFunction.cardFactors_mul`,
`ArithmeticFunction.cardFactors_apply_prime_pow`; `Nat.Coprime.divisorsAntidiagonal`-type bijection
`Nat.divisorsAntidiagonal (m * n)` for coprime `m, n`, or `ArithmeticFunction.IsMultiplicative.mul` after
packaging; `Nat.divisorsAntidiagonal_prime_pow`-type enumeration via `Nat.divisors_prime_pow`). -/
def BwzLocal : Prop :=
  (∀ (w : ℝ) (z : ℂ), bwz w z 1 = 1) ∧
  (∀ (w : ℝ) (z : ℂ) (m n : ℕ), Nat.Coprime m n → bwz w z (m * n) = bwz w z m * bwz w z n) ∧
  (∀ (w : ℝ) (z : ℂ) (j : ℕ), bwz w z (2 ^ j) = dzPP (-z) j) ∧
  (∀ (w : ℝ) (z : ℂ) (q j : ℕ), q.Prime → 2 < q →
    bwz w z (q ^ j) = ∑ i ∈ range (j + 1),
      (if i = 0 then 1 else if (q : ℝ) ≤ w then ((q : ℂ) - 1) / ((q : ℂ) - 2) else 1) *
        z ^ i * dzPP (-z) (j - i))

/-- (i-1) The coefficient identity: `d_z * b_{w,z} = a_w z^Ω` at EVERY `N` (both sides are `0` at `N = 0`).
Cost ~250-400 lines (via `DzInv` and associativity of Dirichlet convolution: package as
`ArithmeticFunction ℂ` and use `mul_assoc`, or regroup sums over `Nat.divisorsAntidiagonal` by hand). -/
def ArithId : Prop :=
  ∀ (w : ℝ) (z : ℂ) (N : ℕ),
    conv (dz z) (bwz w z) N = aw w N * z ^ ArithmeticFunction.cardFactors N

/-- (i-2) The majorant: for every `R1 < 3` there are `σ0 < 1`, `M` and a `z`-free, `w`-free majorant
`B ≥ |b_{w,z}|` (for all `w ≥ 3`, `|z| ≤ R1`) with `∑_{m ≤ n} B(m) m^{-σ0} ≤ M` for every `n`.
(This implies the bound `∑_{m ≤ Y} |b_{w,z}(m)| m^{-σ0} ≤ M` of the goal and gives the summable
majorant `B(m)/m` used for analyticity in (iii).)
Cost ~900-1400 lines: multiplicativity of `bwz w z` (from those of `aw`, `z^Ω`, `dz`), its prime-power
values (`b(2^j) = d_{-z}(2^j)`, `b(q) = z/(q-2)` or `0`, `b(q^j) = ∑_{i≤j} h(q^i) z^i d_{-z}(q^{j-i})`),
`|d_{-z}(p^i)| ≤ d_{R1}(p^i)`, `MajSeries`, `EulerIneq`, and convergence of `∑_q q^{-2σ0}` and of
`∑_q q^{-σ0}/(q-2)` (`Real.summable_nat_rpow_inv`, `Real.summable_one_div_nat_rpow`). -/
def ArithMaj : Prop :=
  ∀ R1 : ℝ, 0 < R1 → R1 < 3 → ∃ (σ0 M : ℝ) (B : ℕ → ℝ), σ0 < 1 ∧
    (∀ n : ℕ, ∑ m ∈ Icc 1 n, B m * (m : ℝ) ^ (-σ0) ≤ M) ∧
    ∀ w : ℝ, 3 ≤ w → ∀ z : ℂ, ‖z‖ ≤ R1 → ∀ m : ℕ, ‖bwz w z m‖ ≤ B m

/-- REQUIRED INTERMEDIATE (i). -/
def Arith : Prop := ArithId ∧ ArithMaj

/-! ## (ii) The mean value: route step (3), generic in `b` -/

/-- REQUIRED INTERMEDIATE (ii). From MV717: for every `R1 > 0`, `σ0 < 1`, `M` there is `C` such that
for every `z` with `|z| ≤ R1`, every `b` with `∑_{m ≤ n} |b(m)| m^{-σ0} ≤ M` for all `n` (`b` may depend
on `z`), and every `X ≥ 3`:
`|∑_{N ≤ X} (d_z * b)(N) - F1(b) X (log X)^{z-1}/Γ(z)| ≤ C X (log X)^{Re z - 2}`.
Cost ~600-900 lines (`ConvRegroup`, `LogPowDiff`, MV717 for `X/m ≥ 2`, `D_z(t) = 1` on `[1, 2)`,
split at `√X`, tails by `m^{σ0-1} ≤ (√X)^{σ0-1}`; `Complex.norm_cpow_eq_rpow_re_of_pos`,
`Complex.differentiable_one_div_Gamma` (bounded on a compact ball: `IsCompact.exists_bound_of_continuousOn`),
`Real.add_pow_le_pow_mul_pow_of_sq_le_sq`-free: `isLittleO_log_rpow_atTop` for `(log X)^A ≤ C X^ε`). -/
def MeanValue : Prop :=
  MV717 → ∀ R1 : ℝ, 0 < R1 → ∀ σ0 M : ℝ, σ0 < 1 → ∃ C : ℝ,
    ∀ z : ℂ, ‖z‖ ≤ R1 → ∀ b : ℕ → ℂ,
      (∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖b m‖ * (m : ℝ) ^ (-σ0) ≤ M) →
      ∀ X : ℝ, 3 ≤ X →
        ‖∑ N ∈ Icc 1 ⌊X⌋₊, conv (dz z) b N -
            F1 b * ((X : ℂ) * ((Real.log X : ℝ) : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹)‖ ≤
          C * X * Real.log X ^ (z.re - 2)

/-! ## (iii) Analyticity: route step (4) -/

/-- (iii-a) `z ↦ F1(b_{w,z})` is analytic on `|z| < R1` and bounded on `|z| ≤ R1`, uniformly in `w ≥ 3`.
Cost ~250-400 lines: each `z ↦ bwz w z m` is a finite sum of products of polynomials in `z`
(`Polynomial.differentiable`, `Differentiable.pow`); the majorant of `ArithMaj` and
`Complex.differentiableOn_tsum_of_summable_norm`; `‖F1‖ ≤ ∑ B(m)/m ≤ M` (`tsum_of_norm_bounded`,
`m^{-1} ≤ m^{-σ0}`). -/
def F1Analytic : Prop :=
  ∀ R1 : ℝ, 0 < R1 → R1 < 3 → ∃ M : ℝ, ∀ w : ℝ, 3 ≤ w →
    DifferentiableOn ℂ (fun z : ℂ => F1 (bwz w z)) (Metric.ball 0 R1) ∧
    ∀ z : ℂ, ‖z‖ ≤ R1 → ‖F1 (bwz w z)‖ ≤ M

/-- (iii-b) CLASSICAL: Cauchy's estimates for the first and second derivatives on a smaller disc.
Cost ~100-150 lines (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` twice, or
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` with `iteratedDeriv_succ`; discs of radius
`(R1 - R2)/2` and `(R1 - R2)/4` centred at `ζ`, `DifferentiableOn.diffContOnCl_ball`,
`DifferentiableOn.deriv` for the open ball). -/
def CauchyEst : Prop :=
  ∀ R2 R1 S0 : ℝ, 0 ≤ R2 → R2 < R1 → ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 R1) →
    (∀ ζ ∈ Metric.ball (0 : ℂ) R1, ‖G ζ‖ ≤ S0) → ∀ ζ : ℂ, ‖ζ‖ ≤ R2 →
      ‖deriv G ζ‖ ≤ 2 * S0 / (R1 - R2) ∧ ‖deriv (deriv G) ζ‖ ≤ 16 * S0 / (R1 - R2) ^ 2

/-- REQUIRED INTERMEDIATE (iii). For `0 < R < R1 < 3` there are `S0, S1, S2` such that for every
`w ≥ 3`: `Gfun w` is analytic on `|z| < R1` and `|G|, |G'|, |G''|` are at most `S0, S1, S2` on `|z| ≤ R`.
Cost ~150-250 lines given `F1Analytic` and `CauchyEst` (`Complex.differentiable_one_div_Gamma`
composed with `z ↦ 1 + z`; its bound on the compact closed ball). -/
def Analytic : Prop :=
  ∀ R R1 : ℝ, 0 < R → R < R1 → R1 < 3 → ∃ S0 S1 S2 : ℝ, ∀ w : ℝ, 3 ≤ w →
    DifferentiableOn ℂ (Gfun w) (Metric.ball 0 R1) ∧
    ∀ ζ : ℂ, ‖ζ‖ ≤ R →
      ‖Gfun w ζ‖ ≤ S0 ∧ ‖deriv (Gfun w) ζ‖ ≤ S1 ∧ ‖deriv (deriv (Gfun w)) ζ‖ ≤ S2

/-! ## (iv) The extraction: route step (5), generic in `a` and `G` -/

/-- (iv-1) CLASSICAL: orthogonality for the coefficients of a finite sum of monomials on a circle
(any real radius; the case `r = 0` is included and true).
Cost ~80-120 lines (`intervalIntegral.integral_finset_sum`, `integral_exp_mul_complex` for `n ≠ k`,
`Complex.exp_int_mul_two_pi_mul_I`, `mul_pow`, `← Complex.exp_nat_mul`). -/
def Orth : Prop :=
  ∀ (S : Finset ℕ) (c : ℕ → ℂ) (e : ℕ → ℕ) (r : ℝ) (k : ℕ),
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        (∑ N ∈ S, c N * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ e N) *
          Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * (r : ℂ) ^ k * ∑ N ∈ S.filter (fun N => e N = k), c N

/-- (iv-2) CLASSICAL: the Fourier coefficients of `t ↦ exp(c e^{it})` (both integrals of route step 5:
`n = k - 1` with `G` replaced by `1`, `n = k - 2` with `G` replaced by `z`).
Cost ~150-250 lines (`Complex.exp_eq_exp_ℂ`, `NormedSpace.exp_eq_tsum`, uniform convergence on the
circle: `intervalIntegral.hasSum_integral_of_dominated_convergence` or `integral_tsum`; orthogonality as in
`Orth`). -/
def ExpSeries : Prop :=
  ∀ (c : ℂ) (n : ℕ),
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (c * Complex.exp ((t : ℂ) * Complex.I)) *
          Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * c ^ n / (n.factorial : ℂ)

/-- (iv-3a) CLASSICAL: `cos t ≤ 1 - 2 t²/π²` on `[-π, π]`.
Cost ~40-80 lines (`Real.cos_eq_one_sub_two_mul_sin_sq`-type identity `cos t = 1 - 2 sin²(t/2)`,
`Real.mul_le_sin` at `|t|/2 ∈ [0, π/2]`, `Real.sin_abs`/evenness). -/
def CosIneq : Prop :=
  ∀ t : ℝ, |t| ≤ Real.pi → Real.cos t ≤ 1 - 2 * t ^ 2 / Real.pi ^ 2

/-- (iv-3) CLASSICAL: the Laplace-type bound `∫_{-π}^{π} 2(1 - cos t) e^{n cos t} dt ≤ C e^n n^{-3/2}`.
Cost ~200-300 lines (`CosIneq`, `Real.one_sub_sq_div_two_le_cos` in the form `1 - cos t ≤ t²/2`,
`intervalIntegral.integral_mono_on`, extension to `ℝ`, `integral_rpow_mul_exp_neg_mul_rpow` with
`p = 2`, `q = 2` on `Ioi 0` and evenness, or `integral_gaussian`-type formulas). -/
def Laplace : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∫ t in (-Real.pi)..Real.pi, 2 * (1 - Real.cos t) * Real.exp ((n : ℝ) * Real.cos t) ≤
      C * Real.exp (n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)

/-- (iv-4) CLASSICAL: Stirling's upper bound `n! ≤ e √n (n/e)^n` for `n ≥ 1` (equality at `n = 1`).
Cost ~40-80 lines (`Stirling.stirlingSeq'_antitone`, `Stirling.stirlingSeq_one`, unfold
`Stirling.stirlingSeq`: `n! / (√(2n) (n/e)^n)`). -/
def StirlingUpper : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n

/-- (iv-5) CLASSICAL: second-order Taylor bound on a disc from a bound on `G''`.
Cost ~80-120 lines (`DifferentiableOn.deriv` on the open ball, `Convex.norm_image_sub_le_of_norm_deriv_le`
twice on `closedBall 0 R` (convex), applied to `deriv G` and to `ζ ↦ G ζ - deriv G r * ζ`). -/
def Taylor2 : Prop :=
  ∀ R R1 S2 : ℝ, 0 < R → R < R1 → ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 R1) →
    (∀ ζ : ℂ, ‖ζ‖ ≤ R → ‖deriv (deriv G) ζ‖ ≤ S2) →
    ∀ z r : ℂ, ‖z‖ ≤ R → ‖r‖ ≤ R → ‖G z - G r - deriv G r * (z - r)‖ ≤ S2 * ‖z - r‖ ^ 2

/-- REQUIRED INTERMEDIATE (iv). For `0 < R < R1` and constants `S2`, `CE` there are `C`, `X0` such that
for every `X ≥ X0`, every `a : ℕ → ℂ` and every `G` analytic on `|z| < R1` with `|G''| ≤ S2` on `|z| ≤ R`
and `|∑_{N ≤ X} a(N) z^{Ω(N)} - X (log X)^{z-1} z G(z)| ≤ CE X (log X)^{Re z - 2}` for `|z| ≤ R`,
and every `k` with `2 ≤ k ≤ R log log X`, writing `y = log log X`:
`|∑_{N ≤ X, Ω(N) = k} a(N) - (X/log X) (y^{k-1}/(k-1)!) G((k-1)/y)| ≤ C (X/log X) (y^{k-1}/(k-1)!) (k/y²)`.
Cost ~700-1000 lines given `Orth`, `ExpSeries`, `Laplace`, `StirlingUpper`, `Taylor2`:
circle `z = r e^{it}`, `r = (k-1)/y`; `(log X)^{z-1} = e^{y z}/log X` (`Complex.cpow_def_of_ne_zero`,
`Complex.ofReal_log`); the linear term vanishes by the choice of `r`; remainder via `Taylor2`,
`|z - r|² = 2 r² (1 - cos t)`, `|e^{yz}| = e^{(k-1) cos t}` (`Complex.norm_exp`), periodicity
(`Function.Periodic.intervalIntegral_add_eq`) to pass from `[0, 2π]` to `[-π, π]`, `Laplace`; error part via
`Complex.norm_cpow_eq_rpow_re_of_pos` and `Re z ≤ r`; Stirling; `(log log X)^3 ≤ log X` for `X ≥ X0`
(`isLittleO_log_rpow_atTop`, `Filter.Tendsto.eventually`); `intervalIntegral.norm_integral_le_of_norm_le`. -/
def Extraction : Prop :=
  ∀ R R1 : ℝ, 0 < R → R < R1 → ∀ S2 CE : ℝ, ∃ C X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ (a : ℕ → ℂ) (G : ℂ → ℂ), DifferentiableOn ℂ G (Metric.ball 0 R1) →
      (∀ ζ : ℂ, ‖ζ‖ ≤ R → ‖deriv (deriv G) ζ‖ ≤ S2) →
      (∀ z : ℂ, ‖z‖ ≤ R →
        ‖∑ N ∈ Icc 1 ⌊X⌋₊, a N * z ^ ArithmeticFunction.cardFactors N -
            (X : ℂ) * ((Real.log X : ℝ) : ℂ) ^ (z - 1) * (z * G z)‖ ≤
          CE * X * Real.log X ^ (z.re - 2)) →
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ R * Real.log (Real.log X) →
        ‖∑ N ∈ (Icc 1 ⌊X⌋₊).filter (fun N : ℕ => ArithmeticFunction.cardFactors N = k), a N -
            ((X / Real.log X * (Real.log (Real.log X) ^ (k - 1) / ((k - 1).factorial : ℝ)) : ℝ) : ℂ) *
              G ((((k : ℝ) - 1) / Real.log (Real.log X) : ℝ) : ℂ)‖ ≤
          C * (X / Real.log X) * (Real.log (Real.log X) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            ((k : ℝ) / Real.log (Real.log X) ^ 2)

/-! ## (v) The value at real `α`: route step (6) -/

/-- (v-a) CLASSICAL: the binomial series in the normalisation of `dzPP`:
`∑_j d_{-α}(p^j) t^j = (1 - t)^α` for real `α` and `|t| < 1`.
Cost ~80-150 lines (`Real.one_add_rpow_hasFPowerSeriesOnBall_zero` at `x = -t`, `binomialSeries`,
`Ring.choose`, `ascPochhammer_eval_neg`-type identity `(-α)^{(j)} = (-1)^j α (α-1) ⋯ (α-j+1)`). -/
def BinomDz : Prop :=
  ∀ (α t : ℝ), |t| < 1 →
    HasSum (fun j : ℕ => dzPP (-(α : ℂ)) j * (t : ℂ) ^ j) (((1 - t) ^ α : ℝ) : ℂ)

/-- REQUIRED INTERMEDIATE (v). For `0 < R < 3` there is `C` such that for every `w ≥ 3`:
`0 ≤ Π(w) ≤ 2`, and for every real `α ∈ [0, R]`: `|Π(w) G_w(α) - Gw(w, α)/Γ(1+α)| ≤ C/w`.
Cost ~700-1000 lines: Euler product for `F1(b_{w,α})` (`EulerProduct.eulerProduct_hasProd` or
`EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum` with the majorant of `ArithMaj`,
via `--uses` of (i)), local factors (`BinomDz` at `t = 1/2` and `t = 1/q`, the geometric series
`hasSum_geometric_of_lt_one`, Cauchy product `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`),
the identity `(1 - 1/(q-1)²)(1 + α/(q(q-2))) = 1 - (1-α)/(q-1)²`, the tail
`∏_{w<q≤Y} (1-1/q)^α/(1-α/q) = 1 + O(1/w)` uniformly in `Y` (`Real.add_one_le_exp`, `Real.log_le_sub_one_of_pos`,
`∑_{q>w} 1/q² ≤ 1/(w-1)`), `Real.Gamma_pos_of_pos`, `Complex.Gamma_ofReal`, continuity of `1/Γ` on `[1, 1+R]`. -/
def Value : Prop :=
  ∀ R : ℝ, 0 < R → R < 3 → ∃ C : ℝ, ∀ w : ℝ, 3 ≤ w →
    (0 ≤ PiW w ∧ PiW w ≤ 2) ∧
    ∀ α : ℝ, 0 ≤ α → α ≤ R →
      ‖((PiW w : ℝ) : ℂ) * Gfun w (α : ℂ) - ((Gw w α / Real.Gamma (1 + α) : ℝ) : ℂ)‖ ≤ C / w

/-! ## Further classical pieces (optional splits of (i) and (ii)) -/

/-- (i-a) CLASSICAL: `d_z * d_{-z} = δ` (Vandermonde for rising factorials on prime powers).
Cost ~150-250 lines (`dz` is multiplicative: top-level audit's `dz_mul`, `dz_prime_pow`; `Ring.add_choose_eq` or
`ascPochhammer` convolution identity; `Nat.sum_divisorsAntidiagonal`, `Nat.divisorsAntidiagonal` of a
prime power, `ArithmeticFunction.IsMultiplicative.mul`). -/
def DzInv : Prop :=
  ∀ (z : ℂ) (N : ℕ), conv (dz z) (dz (-z)) N = if N = 1 then 1 else 0

/-- (i-b) CLASSICAL: the finite Euler-product inequality for a nonnegative multiplicative `f`:
`∑_{1 ≤ m ≤ n} f(m) ≤ ∏_{p ≤ n} ∑_{0 ≤ j ≤ n} f(p^j)`.
Cost ~150-300 lines (`Nat.factorization_prod_pow_eq_self`, `Finset.prod_sum` expansion and an injection,
or `EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum` with finitely supported `f`). -/
def EulerIneq : Prop :=
  ∀ f : ℕ → ℝ, (∀ m, 0 ≤ f m) → f 1 = 1 →
    (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
    ∀ n : ℕ, ∑ m ∈ Icc 1 n, f m ≤
      ∏ p ∈ (Icc 1 n).filter Nat.Prime, ∑ j ∈ range (n + 1), f (p ^ j)

/-- (i-c) CLASSICAL: the majorant series. `c_j = ∑_{i ≤ j} R1^i d_{R1}(p^{j-i})` (the coefficient of
`t^j` in `(1-t)^{-R1} (1 - R1 t)^{-1}`) satisfies `c_j ≤ K ρ^j` when `max(R1, 1) < ρ`.
Cost ~100-200 lines (nonnegativity, the partial sums of `∑ c_j ρ^{-j}` are bounded by
`(1 - 1/ρ)^{-R1} (1 - R1/ρ)^{-1}` via `BinomDz`-type series with `α = -R1`, or an elementary bound
`d_{R1}(p^i) ≤ (i+1)^{⌈R1⌉}`-free route: `ascPochhammer` monotone in the argument and `d_{⌈R1⌉}`). -/
def MajSeries : Prop :=
  ∀ R1 ρ : ℝ, 0 ≤ R1 → R1 < ρ → 1 < ρ → ∃ K : ℝ, ∀ j : ℕ,
    ∑ i ∈ range (j + 1),
        R1 ^ i * ((ascPochhammer ℝ (j - i)).eval R1 / ((j - i).factorial : ℝ)) ≤ K * ρ ^ j

/-- (ii-a) CLASSICAL: regrouping `∑_{N ≤ X} (f * b)(N) = ∑_{m ≤ X} b(m) ∑_{n ≤ X/m} f(n)` (any real `X`).
Cost ~80-150 lines (`Finset.sum_sigma'`, `Nat.mem_divisorsAntidiagonal`, `Finset.sum_bij`,
`Nat.floor_div_nat`, `Nat.le_div_iff_mul_le`). -/
def ConvRegroup : Prop :=
  ∀ (f b : ℕ → ℂ) (X : ℝ),
    ∑ N ∈ Icc 1 ⌊X⌋₊, conv f b N = ∑ m ∈ Icc 1 ⌊X⌋₊, b m * ∑ n ∈ Icc 1 ⌊X / m⌋₊, f n

/-- (ii-b) CLASSICAL: `|(log(X/m))^{z-1} - (log X)^{z-1}| ≤ C log m (log X)^{Re z - 2}` for `1 ≤ m ≤ √X`,
uniformly for `|z| ≤ R1` (mean value theorem for `u ↦ u^{z-1}` on `[log X/2, log X]`; either sign of
`Re z - 2`). Cost ~100-150 lines (`HasDerivAt.cpow_const`, `Convex.norm_image_sub_le_of_norm_deriv_le`
on `Set.Icc` mapped to `ℂ`, or the real-variable `norm_image_sub_le_of_norm_deriv_le_segment'`). -/
def LogPowDiff : Prop :=
  ∀ R1 : ℝ, 0 < R1 → ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ R1 → ∀ X : ℝ, 3 ≤ X → ∀ m : ℕ, 1 ≤ m →
    (m : ℝ) ^ 2 ≤ X →
      ‖((Real.log (X / m) : ℝ) : ℂ) ^ (z - 1) - ((Real.log X : ℝ) : ℂ) ^ (z - 1)‖ ≤
        C * Real.log m * Real.log X ^ (z.re - 2)

end OmegaSDPlan
