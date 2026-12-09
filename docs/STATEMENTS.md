# Formal statements and hypotheses

This index maps every result listed in the *Formal verification* paragraph of
*Two-point Chowla and multiplicative functions at shifted primes* (Scott D. Hughes) to its
Lean 4 headline audit term, statement definition, and exact literature hypotheses.

All 32 terms in [`scripts/AuditAll.lean`](../scripts/AuditAll.lean) depend only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), contain no `sorry`, and assume no
statement of Lü–Wang–Wu `[LWW]` or Pan–Ding `[PD]`.

## Headline results

Abbreviation: `FOUR` denotes the four core engine inputs
`ArcsZS.FordZeta`, `ArcsMS.KhaleZF`, `ArcsMS.FordHurwitz`, `ArcsMS.SWIK`.

| Paper result | Audit term | Statement definition | Literature hypotheses |
|---|---|---|---|
| Theorem 1 (`thm:mobius`) | `AuditNoShiuFinal.mobBody` | `Mob.MobBody` (`src/MobDefs.lean`) | `FOUR` |
| Theorem 2 (`thm:chowla`) | `AuditNoShiuFinal.chowBody` | `Mob.ChowBody` (`src/MobDefs.lean`) | `FOUR` |
| Theorem 3 (`thm:cramer`) | `AuditCramerFinal.cramerBody` | `Cramer.CramerBody` (`src/CramerDefs.lean`) | `FOUR` |
| Proposition 4, first sentence (`prop:sharp`) | `AuditSharp.body1` | `Sharp.Body1` (`src/SharpDefs.lean`) | None |
| Proposition 4, second sentence (`prop:sharp`) | `AuditOpenItems.prop_sharp_log` | `SharpLogMain.Body2Log` (`src/SharpLogMain.lean`) | None |
| Proposition 4, second sentence ($B_0 \gt 0$, `cramExpr`) | `AuditOpenItems.prop_sharp_log_B0` | explicit in `src/AuditOpenItems.lean` | None |
| Proposition 4, uniform $o(x(\log L)/L)$ negation | `AuditOpenItems.cram_sharp_log` | explicit in `src/AuditOpenItems.lean` | None |
| Theorem 3 + Proposition 4 on one shared $B_0 \ge 1$ | `AuditOpenItems.cramer_and_sharp_range` | explicit in `src/AuditOpenItems.lean` | `FOUR` |
| Theorem 5, Möbius form (`thm:divisor`) | `AuditWMobFinal.divMobBody` | `Weighted.DivMobBody` (`src/WeightedDefs.lean`) | `FOUR`, `Trunc.Pollack11` |
| Theorem 5, Cramér form (`thm:divisor`) | `AuditWCramFinal.divCramBody` | `Weighted.DivCramBody` (`src/WeightedDefs.lean`) | `FOUR`, `Trunc.Pollack11` |
| Corollary 6 (`cor:titchmarsh`) | `FinalTitch.titchBody` | `Titch.TitchBody` (`src/TitchCorDefs.lean`) | `FOUR`, `Trunc.Pollack11` |
| Theorem 7, Möbius form (`thm:weighted`) | `AuditWMobFinal.wMobBody` | `Weighted.WMobBody` (`src/WeightedDefs.lean`) | `FOUR`, `Trunc.Pollack11` |
| Theorem 7, Cramér form (`thm:weighted`) | `AuditWCramFinal.wCramBody` | `Weighted.WCramBody` (`src/WeightedDefs.lean`) | `FOUR`, `Trunc.Pollack11` |
| Corollary 8 (`cor:squares`) | `FinalSqEval.corSquares` | `SqEval.SqEvalBody` (`src/SqEvalDefs.lean`) | `FOUR`, `Trunc.Pollack11`, `SqEval.LandauShanks` |
| Corollary 9, $\lambda$ (`cor:two`) | `AuditNoShiuFinal.twoLam` | `Two.PairBody Two.lam` (`src/TwoDefs.lean`) | `FOUR` |
| Corollary 9, $\mu$ (`cor:two`) | `AuditNoShiuFinal.twoMu` | `Two.PairBody Two.mu` (`src/TwoDefs.lean`) | `FOUR` |
| Corollary 9, $\lambda$ signs (`cor:two`) | `AuditNoShiuFinal.twoSignLam` | `Two.SignLamBody` (`src/TwoDefs.lean`) | `FOUR` |
| Corollary 9, $\mu$ signs (`cor:two`) | `AuditNoShiuFinal.twoSignMu` | `Two.SignMuBody` (`src/TwoDefs.lean`) | `FOUR` |
| Corollary 10, $\mu$ (`cor:parity`) | `AuditNoShiuFinal.parMuPi` | `Par.ParPiBody Par.mu` (`src/ParDefs.lean`) | `FOUR` |
| Corollary 10, $\lambda$ (`cor:parity`) | `AuditNoShiuFinal.parLamPi` | `Par.ParPiBody Par.lam` (`src/ParDefs.lean`) | `FOUR` |
| Corollary 10, $\nu = 2$ $o(\pi(x))$ (`cor:parity`) | `AuditNoShiuFinal.lww` | explicit in `src/AuditNoShiuFinal.lean` | `FOUR` |
| Corollary 10, rough primes (`cor:parity`) | `AuditPar2.body` | `Par2.Body` (`src/Par2Defs.lean`) | `FOUR` |
| Corollary 11, first part (`cor:additive`) | `AuditParFinal.add` | `∃ B0, Par.CramerAt B0 ∧ Par.AddAt B0` (`src/ParDefs.lean`) | `FOUR` |
| Corollary 11, second part (`cor:additive`) | `AuditOmFinal.finalPiBody` | `OmFinal.FinalPiBody` (`src/OmFinalDefs.lean`) | `FOUR`, `Trunc.Pollack11`, `OmegaSD.MV717`, `OmFinal.PNT` |
| Corollary 11, second part ($x/L^2$ form) | `AuditOmFinal.finalBody` | `OmFinal.FinalBody` (`src/OmFinalDefs.lean`) | `FOUR`, `Trunc.Pollack11`, `OmegaSD.MV717` |
| Lemma 19 (`lem:romega`) | `AuditOmFinal.romegaBody` | `OmFinal.RomegaBody` (`src/OmFinalDefs.lean`) | `Trunc.Pollack11` |
| Theorem 12, joint single-$K_0$ (`thm:cofactor`) | `AuditOpenItems.thm_cofactor_joint` | `JointThmCof.JointStdBody` (`src/JointThmCof.lean`) | `FOUR` |
| Theorem 12, general bands display 1 | `AuditNoShiuFinal.body1` | `ThmCof.Body1` (`src/ThmCofDefs.lean`) | `FOUR` |
| Corollary 13, first part (`cor:moduli`) | `AuditModuli.moduliBody` | `Moduli.ModuliBody` (`src/ModuliDefs.lean`) | `FOUR` |
| Corollary 13, second part (`cor:moduli`) | `AuditModuli2.body` | `Moduli2.Body` (`src/Moduli2Defs.lean`) | `FOUR` |
| Theorem 36, joint single-$K_0$ (`thm:low`) | `AuditOpenItems.thm_low_joint` | `JointThmCof.JointLowBody` (`src/JointThmCof.lean`) | `FOUR` |
| Corollary 37 (`cor:modulilow`) | `AuditModuliLow.body` | `ModuliLow.Body` (`src/ModuliLowDefs.lean`) | `FOUR` |

## Literature hypotheses

No other unproved mathematical statement appears as a hypothesis in any audit term.

| Lean hypothesis | Source file | Mathematical source |
|---|---|---|
| `ArcsZS.FordZeta` | `src/ZsDefs.lean` | K. Ford, *Vinogradov's integral and bounds for the Riemann zeta function*, Proc. LMS 85 (2002) / arXiv:1910.08209, Theorem 1 (first inequality, $\lvert\zeta(\sigma+it)\rvert \le 76.2\, t^{4.45(1-\sigma)^{3/2}} (\log t)^{2/3}$) |
| `ArcsMS.FordHurwitz` | `src/MsDefs.lean` | K. Ford, Theorem 1 (second inequality, Hurwitz zeta bound) |
| `ArcsMS.KhaleZF` | `src/MsDefs.lean` | T. Khale, *An explicit Vinogradov–Korobov zero-free region for Dirichlet $L$-functions*, Q. J. Math. 75 (2024) / arXiv:2210.06457v1, Theorem 1.1 |
| `ArcsMS.SWIK` | `src/MsDefs.lean` | H. Iwaniec and E. Kowalski, *Analytic Number Theory* (AMS 2004), Corollary 5.29, (5.80) (with range $x \ge 2$) |
| `Trunc.Pollack11` | `src/TruncDefs.lean` | P. Pollack, *Nonnegative multiplicative functions on sifted sets, and the square roots of $-1$ modulo shifted primes*, Glasgow Math. J. 62 (2020), Theorem 1.1 |
| `SqEval.LandauShanks` | `src/SqEvalDefs.lean` | Landau's theorem on sums of two squares with error $O(Y(\log Y)^{-3/2})$ |
| `OmegaSD.MV717` | `src/OmegaSDDefs.lean` | H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I* (CUP 2007), Theorem 7.17 |
| `OmFinal.PNT` | `src/OmFinalDefs.lean` | Prime number theorem $\pi(x) \sim x / \log x$ (used only to write the main term of Corollary 11 with $\pi(x)$) |

## Notes on routes and deviations

- **No Shiu bound:** The paper cites Shiu's theorem in the proof of the cofactor bound; the formal
  proofs bypass Shiu's theorem completely and do not take it as a hypothesis.
- **Bombieri–Vinogradov, Selberg sieve, and fundamental lemma are proved in Lean:** The formal
  proofs of Proposition 4 and Corollaries 10, 13, 37 do not take Bombieri–Vinogradov, Selberg's
  sieve, or the fundamental lemma of sieve theory as hypotheses; all three are proved inside this
  repository (`vendor/bv_goldbach/`, `src/SS4*.lean`, and `src/FundLemma*.lean`).
- **Statement correspondence:** Every formal statement listed above is the printed statement (with
  the conventions of Section 1 written out, including omission of nonpositive arguments) or implies
  it. In particular, `AuditOpenItems.thm_cofactor_joint` and `AuditOpenItems.thm_low_joint` use a
  single shared $K_0$, $B$, $C_{\flat,0}$, and $(C, x_0)$ across both estimates simultaneously, and
  `AuditOpenItems.prop_sharp_log` proves the full $x(\log L)/L$ lower bound for every $\nu \ne 0$
  (even or odd) and every $2\lvert\nu\rvert \le w \le \exp(L^{1/2})$, and
  `AuditOpenItems.prop_sharp_log_B0` specializes this to $L^{B_0} \le w \le \exp(L^{1/2})$ for
  every $B_0 \gt 0$.
- **Proof-text scope:** The Lean files certify the formal statements under the hypotheses tabulated
  above; the prose proofs of the paper were not themselves translated line by line.
