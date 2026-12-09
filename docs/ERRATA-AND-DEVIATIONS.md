# Errata and deviations

Comparison of the formal Lean 4 statements and hypotheses in this repository against
*Two-point Chowla and multiplicative functions at shifted primes* (Scott D. Hughes) and its cited
literature inputs.

## Summary counts

| Source | Errata | Deviations |
|---|---:|---:|
| *Two-point Chowla and multiplicative functions at shifted primes* (15 main results + Lemma 19) | 0 | 3 |
| Cited literature hypotheses (8 inputs) | 0 | 1 |
| Internal auxiliary sieve interface (`FundLemmaDefs.lean` vs. Friedlander–Iwaniec Thm. 6.9) | 0 | 2 |
| **Total** | **0** | **6** |

## Paper statements (0 errata, 3 route/presentation deviations)

Every formal statement corresponding to the 15 results listed in the paper's *Formal verification*
paragraph (Theorems 1, 2, 3, 5, 7, 12, 36; Proposition 4; Corollaries 6, 8, 9, 10, 11, 13, 37) and
Lemma 19 is the printed statement (with the conventions of Section 1 written out, including the
omission of terms at nonpositive integer arguments) or strictly implies it.

1. **No Shiu bound used:** The paper cites Shiu's theorem on multiplicative functions in arithmetic
   progressions in the proof of the cofactor bound. The formal proofs avoid Shiu's theorem entirely
   and do not take it as a hypothesis.
2. **Proved-in-Lean analytic inputs:** The formal proofs do not take the Bombieri–Vinogradov
   theorem, Selberg's sieve, or the fundamental lemma of sieve theory as hypotheses; all three are
   proved inside this repository (`vendor/bv_goldbach/`, `src/SS4*.lean`, `src/FundLemma*.lean`).
3. **Proof-text scope:** The Lean kernels certify the formal statements under the eight named
   literature hypotheses in [`docs/STATEMENTS.md`](STATEMENTS.md); the prose proofs of the paper
   were not themselves translated line by line. (One minor single-point convention note: in
   `SqEvalDefs.lean` for Corollary 8, $p + \nu = 0$ can be counted as $0^2 + 0^2$ when $-\nu$ is
   prime, whereas the paper omits nonpositive arguments; for fixed $\nu$ this changes the count by
   at most $1$, which is absorbed by the stated asymptotic error term.)

## Cited literature hypotheses (0 errata, 1 explicit-range clarification)

1. **`ArcsMS.SWIK` (`src/MsDefs.lean`) vs. Iwaniec–Kowalski (5.80):** Iwaniec and Kowalski print
   the range $x \ge 2$ explicitly for (5.77)–(5.78) and omit repeating it on (5.80); the formal
   statement `ArcsMS.SWIK` supplies $x \ge 2$ explicitly so that $\log x \gt 0$.

## Auxiliary internal sieve interface (0 errata, 2 deliberate scope tightenings)

The fundamental lemma interface `FundLemma.Lower` / `FundLemma.Upper` (`src/FundLemmaDefs.lean`,
proved unconditionally in `src/AuditFundLemma.lean` and used internally in Proposition 4 and
Corollaries 10, 13, 37) departs deliberately from the printed Friedlander–Iwaniec Theorem 6.9 in
two ways (both harmless because the interface is proved, not assumed):

1. **Parameter boundaries:** Stated for $\kappa \gt 0$ and $K \ge 1$ (printed: $\kappa \ge 0$,
   $K \gt 1$), with the upper bound requiring $D \ge z^{9\kappa + 2}$ rather than $z^{9\kappa + 1}$
   (matching Proposition 6.7's requirement $s \ge \beta + 1$ with $\beta = 9\kappa + 1$).
2. **Remainder form:** Uses the absolute remainder $\sum_{d \mid P(z),\, d \lt D} \lvert r_d\rvert$
   rather than the signed sieve-weight remainder $\sum \lambda_d^{\pm} r_d$.
