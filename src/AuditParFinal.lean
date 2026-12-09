import AuditPA
import AuditCramerFinal
import AuditMobFinal

/-!
Audit composition for Parity. The stage's five targets (ParDefs.lean a837848f…) are
`AuditPA.n76 : Par.MainMu`, `AuditPA.n77 : Par.MainLam`, `AuditPA.n78 : Par.MainPi`, `AuditPA.n80 : Par.MainLWW`,
`AuditPA.n82 : Par.MainAdd` (assembled from the constituent proof modules).
Hypotheses discharged by earlier audits:
* `Cramer.CramerBody` by `AuditCramerFinal.cramerBody` (Cramer; FordZeta, KhaleZF, FordHurwitz, SWIK;
 no ShiuTau3);
* `Mob.MobBody` by `AuditMobFinal.mobBody` (Mobius; see `AuditNoShiuFinal` for the Shiu-free
  recomposition used by the headline audit terms).
`Par.CramerAt` is reached from `Cramer.CramerBody` by the module's pin n38 (`ParPins.CramerPin`).
-/

namespace AuditParFinal

/-- cor:parity, first sentence, for `μ`: `∑_{p ≤ x} μ(p + ν) ≪ x L^{-3/2+η}`. -/
theorem mu (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Par.ParBody Par.mu :=
  AuditPA.n76 (AuditCramerFinal.cramerBody hF hk hf hs) (AuditMobFinal.mobBody hF hk hf hs hShiu)

/-- cor:parity, first sentence, for `λ`. -/
theorem lam (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Par.ParBody Par.lam :=
  AuditPA.n77 (AuditCramerFinal.cramerBody hF hk hf hs) (AuditMobFinal.mobBody hF hk hf hs hShiu)

/-- As printed (line 156), for `μ`: `≪ π(x) L^{-1/2+η}`. -/
theorem muPi (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Par.ParPiBody Par.mu :=
  AuditPA.n78 Par.mu (mu hF hk hf hs hShiu)

/-- As printed (line 156), for `λ`. -/
theorem lamPi (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Par.ParPiBody Par.lam :=
  AuditPA.n78 Par.lam (lam hF hk hf hs hShiu)

/-- `∑_{p ≤ x} μ(p + ν) = o(π(x))` for every `ν ≠ 0`. -/
theorem muLittleO (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Par.LittleO Par.mu :=
  AuditPA.n80 Par.mu (muPi hF hk hf hs hShiu)

/-- `∑_{p ≤ x} λ(p + ν) = o(π(x))` for every `ν ≠ 0`. -/
theorem lamLittleO (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Par.LittleO Par.lam :=
  AuditPA.n80 Par.lam (lamPi hF hk hf hs hShiu)

/-- The statement announced in [LWW] (line 64): `∑_{p ≤ x} μ(p + 2) = o(π(x))`, written out. -/
theorem lww (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) :
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Mob.atInt Par.mu ((p : ℤ) + 2)‖ ≤
        ε * (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
  muLittleO hF hk hf hs hShiu 2 (by norm_num)

/-- cor:additive, first assertion, at the `B_0` of Theorem thm:cramer (no ShiuTau3). -/
theorem add (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    ∃ B0 : ℝ, Par.CramerAt B0 ∧ Par.AddAt B0 := by
  obtain ⟨B0, h⟩ := Iff.mp AuditPA.n38 (AuditCramerFinal.cramerBody hF hk hf hs)
  exact ⟨B0, h, AuditPA.n82 B0 h⟩

end AuditParFinal
