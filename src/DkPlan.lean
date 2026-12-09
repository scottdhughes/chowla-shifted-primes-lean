import DkModelDefs

/-!
# Plan file for DkModel (the one plan file of the stage; it imports `DkModelDefs` only)

Statements only, no proofs. Each `def ... : Prop` below is one node; the other `def`s are the objects of the route
(S0)-(S7) of the stage goal. Fix `k ≥ 1`, `h ≠ 0`, `2 ≤ w`, `|h| < w` (so every prime of `h` is `< w`).

Objects. `PP w h` : the primes `q ≤ w` with `q ∤ h`; `Pw w h = ∏_{q ∈ PP} q`; `Ival x h` : the positive integers `N`
with `max(0,h) < N ≤ ⌊x⌋ + h` (the values of `N = n + h`, `1 ≤ n ≤ ⌊x⌋`, `N ≥ 1`); `vw h w N = cZ(w) 1[(N,h) = 1]
∏_{q ∈ PP, q ∤ N} (1 − 1/(q−1))` (S4); `Ae e = ∑_{N ∈ I, (N,h)=1, e ∣ N−h} d_k(N)`; `Be e = ∑_{N ∈ I, (N,he)=1} d_k(N)`;
`De e = Ae e − Be e/φ(e)` (for `e ∣ P` it is the contribution of the nonprincipal characters mod `e`, since
`(e,h) = 1`); `E0 k x = x^{1/(4k)}`; `Uw k h w` : the arithmetic function `U` of (S5), a Dirichlet product of the
factors `Ufac k h q = (q/(q−1)) E_q^k` (`q ∣ h`) and `(q/(q−1)) (1 − E_q^k/(q−1))` (`q ∤ h`), `E_q = δ − 1_q`.

Statements (required intermediates of the goal, and seams):
* `Sieve` : (S0) with (S4), one exact identity: the left side of `DkModelBody` is
 `∑_{N ∈ I} d_k(N) v(N) + cZ(w) (∑_{e ∣ P, e ≤ E} μ(e) D(e) + ∑_{e ∣ P, e > E} μ(e) A(e) − ∑_{e ∣ P, e > E} μ(e) B(e)/φ(e))`,
 for every real `E`.
* `Rankin` : seam inside (S1): `∑_{n ≤ x} #{e ∣ P : e ∣ n, e > E}² ≤ C x (log w)^7 E^{−1/log w}`.
* `Large` : (S1): the large `e` (`e > E0`) contribute `O(x (1 + log 2x)^{(k²−1)/2} (log w)^{7/2} e^{−L/(8k log w)})`.
* `S2a` : (S2a): a completely multiplicative `ψ` with `|ψ| ≤ 1` and partial sums `≤ q` has
 `|∑_{N ≤ X} ψ(N) d_k(N)| ≤ C_k q X^{1−1/k} (1 + log X)^{k−1}`.
* `NonPrinc` : the nonprincipal total of (S2): `|∑_{e ∣ P, e ≤ E0} μ(e) D(e)| ≤ C x^{1−1/(2k)} (1 + log 2x)^{k−1}`.
* `Tail` : (S3): `|∑_{e ∣ P, e > E0} μ(e) B(e)/φ(e)| ≤ C x (1 + log 2x)^{k²−1} (log w)^6 e^{−L/(4k log w)}`.
* `S5a`, `S5b`, `S5c` : (S5)(a) `(d_k * U)(N) = d_k(N) v(N)` for `N ≥ 1`; (b) `LSeries U = Titch.Aw k h w`;
 (c) `∑_m |U(m)| m^{−1/2} ≤ M(k,h)` uniformly in `w`.
* `Eval` : (S6) for `∑_{N ≤ X}`, `X ≥ 1`; `EvalI` : seam, (S6) moved to `N ∈ I` and to `x Q(log x)`.
* `Collect` : seam, (S7): the four error terms are at most `K (x L^{k−1} (log w)^{k−1}/w + x e^{−L/(9k log w)})`.

How they combine. Root: `DkModel.MainDkModel` from `Sieve`, `Large`, `NonPrinc`, `Tail`, `EvalI`, `Collect`.
Below: `Large` from `Rankin`; `NonPrinc` from `S2a`; `Eval` from `S5a`, `S5b`, `S5c`; `EvalI` from `Eval`.
All constants are named by an `∃` placed after `k` and `h` and before `x`; `w` is quantified after `x`.
-/

namespace DkPlan

open Finset

/-- The primes `q ≤ w` that do not divide `h` (the set `PP` of the route). -/
noncomputable def PP (w : ℝ) (h : ℤ) : Finset ℕ :=
  ((Icc 1 ⌊w⌋₊).filter Nat.Prime).filter (fun q : ℕ => ¬ ((q : ℤ) ∣ h))

/-- `P = ∏_{q ∈ PP} q`. -/
noncomputable def Pw (w : ℝ) (h : ℤ) : ℕ := ∏ q ∈ PP w h, q

/-- The interval `I = (max(0,h), ⌊x⌋ + h]` of `N = n + h`, as a finite set of positive integers. -/
noncomputable def Ival (x : ℝ) (h : ℤ) : Finset ℕ := Ioc h.toNat (((⌊x⌋₊ : ℤ) + h).toNat)

/-- `v(N) = cZ(w) 1[(N, h) = 1] ∏_{q ∈ PP, q ∤ N} (1 − 1/(q − 1))` (S4). -/
noncomputable def vw (h : ℤ) (w : ℝ) (N : ℕ) : ℝ :=
  DkModel.cZ w * (if Nat.Coprime N h.natAbs then 1 else 0) *
    ∏ q ∈ (PP w h).filter (fun q : ℕ => ¬ q ∣ N), (1 - 1 / ((q : ℝ) - 1))

/-- `A(e) = ∑_{N ∈ I, (N, h) = 1, e ∣ N − h} d_k(N)`. -/
noncomputable def Ae (k : ℕ) (h : ℤ) (x : ℝ) (e : ℕ) : ℂ :=
  ∑ N ∈ (Ival x h).filter (fun N : ℕ => Nat.Coprime N h.natAbs ∧ (e : ℤ) ∣ (N : ℤ) - h), Titch.dk k N

/-- `B(e) = ∑_{N ∈ I, (N, h e) = 1} d_k(N)`. -/
noncomputable def Be (k : ℕ) (h : ℤ) (x : ℝ) (e : ℕ) : ℂ :=
  ∑ N ∈ (Ival x h).filter (fun N : ℕ => Nat.Coprime N (h.natAbs * e)), Titch.dk k N

/-- `D(e) = A(e) − B(e)/φ(e)`. -/
noncomputable def De (k : ℕ) (h : ℤ) (x : ℝ) (e : ℕ) : ℂ :=
  Ae k h x e - Be k h x e / (Nat.totient e : ℂ)

/-- `E0 = x^{1/(4k)}`. -/
noncomputable def E0 (k : ℕ) (x : ℝ) : ℝ := x ^ (1 / (4 * (k : ℝ)))

/-- The arithmetic function `c δ` (the constant `c` in the ring of arithmetic functions). -/
noncomputable def cst (c : ℂ) : ArithmeticFunction ℂ := ⟨fun n => if n = 1 then c else 0, by simp⟩

/-- The indicator of `q ≥ 1` as an arithmetic function. -/
noncomputable def ind (q : ℕ) : ArithmeticFunction ℂ := ⟨fun n => if n = q ∧ n ≠ 0 then 1 else 0, by simp⟩

/-- The factor `U_q` of (S5): `(q/(q−1)) E_q^k` if `q ∣ h`, `(q/(q−1)) (1 − E_q^k/(q−1))` if not, `E_q = 1 − 1_q`. -/
noncomputable def Ufac (k : ℕ) (h : ℤ) (q : ℕ) : ArithmeticFunction ℂ :=
  if (q : ℤ) ∣ h then cst ((q : ℂ) / ((q : ℂ) - 1)) * (1 - ind q) ^ k
  else cst ((q : ℂ) / ((q : ℂ) - 1)) * (1 - cst (1 / ((q : ℂ) - 1)) * (1 - ind q) ^ k)

/-- `U = ∏_{q ≤ w prime} U_q` (Dirichlet product). -/
noncomputable def Uw (k : ℕ) (h : ℤ) (w : ℝ) : ArithmeticFunction ℂ :=
  ∏ q ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, Ufac k h q

/-- (S0) with (S4): the exact identity for the sieved sum, for every real split point `E`. -/
def Sieve : Prop :=
  ∀ (k : ℕ) (h : ℤ) (x w E : ℝ), h ≠ 0 → ((|h| : ℤ) : ℝ) < w →
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((DkModel.Lw w n : ℝ) : ℂ) * DkModel.atInt (Titch.dk k) ((n : ℤ) + h) =
      ∑ N ∈ Ival x h, Titch.dk k N * ((vw h w N : ℝ) : ℂ) +
        ((DkModel.cZ w : ℝ) : ℂ) *
          (∑ e ∈ (Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ E),
              ((ArithmeticFunction.moebius e : ℤ) : ℂ) * De k h x e +
            ∑ e ∈ (Pw w h).divisors.filter (fun e : ℕ => E < (e : ℝ)),
              ((ArithmeticFunction.moebius e : ℤ) : ℂ) * Ae k h x e -
            ∑ e ∈ (Pw w h).divisors.filter (fun e : ℕ => E < (e : ℝ)),
              ((ArithmeticFunction.moebius e : ℤ) : ℂ) * Be k h x e / (Nat.totient e : ℂ))

/-- Seam inside (S1), Rankin: `∑_{1 ≤ n ≤ x} #{e ∣ P : e ∣ n, e > E}² ≤ C x (log w)^7 E^{−1/log w}`, `C` absolute. -/
def Rankin : Prop :=
  DkModel.RecipAbs → ∃ C : ℝ, ∀ (h : ℤ) (x w E : ℝ), h ≠ 0 → 1 ≤ x → 2 ≤ w → 1 ≤ E →
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((((Pw w h).divisors.filter (fun e : ℕ => e ∣ n ∧ E < (e : ℝ))).card : ℕ) : ℝ) ^ 2 ≤
      C * x * Real.log w ^ 7 * E ^ (-(1 / Real.log w))

/-- (S1): the large `e` contribute `O(x (1 + log 2x)^{(k²−1)/2} (log w)^{7/2} exp(−L/(8k log w)))`. -/
def Large : Prop :=
  DkModel.RecipAbs → DkModel.DkMoment →
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ C x0 : ℝ, ∀ x w : ℝ, x0 ≤ x → 2 ≤ w → ((|h| : ℤ) : ℝ) < w →
    ‖∑ e ∈ (Pw w h).divisors.filter (fun e : ℕ => E0 k x < (e : ℝ)),
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) * Ae k h x e‖ ≤
      C * x * (1 + Real.log (2 * x)) ^ (((k : ℝ) ^ 2 - 1) / 2) * Real.log w ^ ((7 : ℝ) / 2) *
        Real.exp (-(Real.log x) / (8 * (k : ℝ) * Real.log w))

/-- (S2a): no character in the statement. -/
def S2a : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ (ψ : ℕ → ℂ) (q X : ℝ),
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ψ (m * n) = ψ m * ψ n) → (∀ n : ℕ, ‖ψ n‖ ≤ 1) → 1 ≤ q →
    (∀ Y : ℝ, ‖∑ n ∈ Icc 1 ⌊Y⌋₊, ψ n‖ ≤ q) → 1 ≤ X →
    ‖∑ N ∈ Icc 1 ⌊X⌋₊, ψ N * Titch.dk k N‖ ≤ C * q * X ^ (1 - 1 / (k : ℝ)) * (1 + Real.log X) ^ (k - 1)

/-- The nonprincipal total of (S2): `|∑_{e ∣ P, e ≤ E0} μ(e) D(e)| ≤ C x^{1−1/(2k)} (1 + log 2x)^{k−1}`. -/
def NonPrinc : Prop :=
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ C x0 : ℝ, ∀ x w : ℝ, x0 ≤ x → 2 ≤ w → ((|h| : ℤ) : ℝ) < w →
    ‖∑ e ∈ (Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ E0 k x),
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) * De k h x e‖ ≤
      C * x ^ (1 - 1 / (2 * (k : ℝ))) * (1 + Real.log (2 * x)) ^ (k - 1)

/-- (S3): the principal terms with `e > E0`. -/
def Tail : Prop :=
  DkModel.RecipAbs → DkModel.DkMoment →
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ C x0 : ℝ, ∀ x w : ℝ, x0 ≤ x → 2 ≤ w → ((|h| : ℤ) : ℝ) < w →
    ‖∑ e ∈ (Pw w h).divisors.filter (fun e : ℕ => E0 k x < (e : ℝ)),
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) * Be k h x e / (Nat.totient e : ℂ)‖ ≤
      C * x * (1 + Real.log (2 * x)) ^ (k ^ 2 - 1) * Real.log w ^ 6 *
        Real.exp (-(Real.log x) / (4 * (k : ℝ) * Real.log w))

/-- (S5)(a): `(d_k * U)(N) = d_k(N) v(N)` for `N ≥ 1`. -/
def S5a : Prop :=
  ∀ (k : ℕ) (h : ℤ) (w : ℝ) (N : ℕ), h ≠ 0 → ((|h| : ℤ) : ℝ) < w → 1 ≤ N →
    ∑ d ∈ N.divisors, Titch.dk k d * Uw k h w (N / d) = Titch.dk k N * ((vw h w N : ℝ) : ℂ)

/-- (S5)(b): `LSeries U = Titch.Aw k h w`. -/
def S5b : Prop :=
  ∀ (k : ℕ) (h : ℤ) (w : ℝ), LSeries (fun n => Uw k h w n) = Titch.Aw k h w

/-- (S5)(c): `∑_m |U(m)| m^{−1/2} ≤ M(k, h)`, uniformly in `w`. -/
def S5c : Prop :=
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ M : ℝ, ∀ w : ℝ,
    Summable (fun m : ℕ => ‖Uw k h w m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      ∑' m : ℕ, ‖Uw k h w m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M

/-- (S6): `∑_{N ≤ X} d_k(N) v(N) = X Q(log X) + O(X (1 + log X)^{k−1} (log w)^{k−1}/w + X^{1−1/(2k)})`, `X ≥ 1`. -/
def Eval : Prop :=
  Titch.DkTwistBody → Titch.TailBody →
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ C : ℝ, ∀ X w : ℝ, 1 ≤ X → 2 ≤ w → ((|h| : ℤ) : ℝ) < w →
    ‖∑ N ∈ Icc 1 ⌊X⌋₊, Titch.dk k N * ((vw h w N : ℝ) : ℂ) - (X : ℂ) * Titch.Q k h (Real.log X)‖ ≤
      C * (X * (1 + Real.log X) ^ (k - 1) * Real.log w ^ (k - 1) / w + X ^ (1 - 1 / (2 * (k : ℝ))))

/-- Seam, (S6) at `N ∈ I` and at `x Q(log x)`; `cZ(w)` bounds the terms `N ≤ max(0,h)` (`|v| ≤ cZ`). -/
def EvalI : Prop :=
  Titch.DkTwistBody → Titch.TailBody →
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ C x0 : ℝ, ∀ x w : ℝ, x0 ≤ x → 2 ≤ w → ((|h| : ℤ) : ℝ) < w →
    ‖∑ N ∈ Ival x h, Titch.dk k N * ((vw h w N : ℝ) : ℂ) - (x : ℂ) * Titch.Q k h (Real.log x)‖ ≤
      C * (x * (1 + Real.log x) ^ (k - 1) * Real.log w ^ (k - 1) / w + x ^ (1 - 1 / (2 * (k : ℝ))) +
        DkModel.cZ w)

/-- Seam, (S7): the error terms of `EvalI`, `NonPrinc`, `Large`, `Tail` (the last three times `cZ(w)`) are at most
`K (x L^{k−1} (log w)^{k−1}/w + x exp(−L/(9k log w)))` for `x ≥ x0` and `2 ≤ w ≤ exp(L^{1/2})`. -/
def Collect : Prop :=
  DkModel.CZLog → ∀ k : ℕ, 1 ≤ k → ∀ C1 C2 C3 C6 : ℝ, ∃ K x0 : ℝ, ∀ x w : ℝ, x0 ≤ x → 2 ≤ w →
    w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
    C6 * (x * (1 + Real.log x) ^ (k - 1) * Real.log w ^ (k - 1) / w + x ^ (1 - 1 / (2 * (k : ℝ))) +
        DkModel.cZ w) +
      DkModel.cZ w * (C2 * x ^ (1 - 1 / (2 * (k : ℝ))) * (1 + Real.log (2 * x)) ^ (k - 1) +
        C1 * x * (1 + Real.log (2 * x)) ^ (((k : ℝ) ^ 2 - 1) / 2) * Real.log w ^ ((7 : ℝ) / 2) *
          Real.exp (-(Real.log x) / (8 * (k : ℝ) * Real.log w)) +
        C3 * x * (1 + Real.log (2 * x)) ^ (k ^ 2 - 1) * Real.log w ^ 6 *
          Real.exp (-(Real.log x) / (4 * (k : ℝ) * Real.log w))) ≤
    K * (x * Real.log x ^ (k - 1) * Real.log w ^ (k - 1) / w +
      x * Real.exp (-(Real.log x) / (9 * (k : ℝ) * Real.log w)))

end DkPlan
