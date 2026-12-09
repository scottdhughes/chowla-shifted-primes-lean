import AuditNS
import AuditEngineFinal
import AuditTypeIFinal
import AuditRoughFinal
import AuditMobFinal
import AuditTwoFinal
import AuditThmCofFinal
import AuditParFinal

/-!
Audit composition for NoShiu. `AuditNS.n42 : NoShiu.Main` is the module's target
(NoShiuDefs.lean 160b37a1…; assembled from the constituent proof modules):
`EngineBody → TypeIBody → ApBody → RoughABody → VIn → Cof.CofBody`, i.e. `Cof.Main` without `Cof.ShiuTau3`.
Its five hypotheses are discharged exactly as in the cofactor audit (`AuditCofFinal.cofBody`), with no ShiuTau3:
* `AuditEngineFinal.engineBody` (Engine) and `AuditEngineFinal.vin` (Mertens);
* `AuditTypeIFinal.typeIBody`, `AuditTypeIFinal.apBody` (TypeI, no hypothesis);
* `AuditRoughFinal.roughA` (Rough, from Khale and Ford).
Then every downstream audited target that took ShiuTau3 only through `Cof.CofBody` is recomposed from
`cofBody` below, with the stage roots of those audits unchanged (AuditMO, AuditTW, AuditTC, AuditPA).
-/

namespace AuditNoShiuFinal

/-- The first bound of (eq:cofactorg), from the four literature inputs of thm:engine only. -/
theorem cofBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Cof.CofBody :=
  AuditNS.n42 (AuditEngineFinal.engineBody hF hk hf hs) AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody
    (AuditRoughFinal.roughA hk hf) AuditEngineFinal.vin

/-- thm:mobius as frozen (`Mob.MobBody`), without ShiuTau3. -/
theorem mobBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Mob.MobBody :=
  AuditMO.n51 (cofBody hF hk hf hs) AuditMobFinal.vThree

/-- thm:chowla as frozen (`Mob.ChowBody`), without ShiuTau3. -/
theorem chowBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Mob.ChowBody :=
  AuditMO.n52 (cofBody hF hk hf hs) AuditMobFinal.vThree

/-- cor:two, the four statements, without ShiuTau3. -/
theorem twoLam (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Two.PairBody Two.lam :=
  AuditTW.n37 (chowBody hF hk hf hs)

theorem twoMu (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Two.PairBody Two.mu :=
  AuditTW.n41 (chowBody hF hk hf hs)

theorem twoSignLam (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Two.SignLamBody :=
  AuditTW.n46 (chowBody hF hk hf hs) (AuditTwoFinal.muPNT hk hf)

theorem twoSignMu (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Two.SignMuBody :=
  AuditTW.n56 (chowBody hF hk hf hs) (AuditTwoFinal.muPNT hk hf) hs

/-- thm:cofactor (first display), thm:low and the standard start, without ShiuTau3. -/
theorem body1 (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    ThmCof.Body1 :=
  AuditTC.n39 (cofBody hF hk hf hs)

theorem low (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    ThmCof.Low1Body ∧ ThmCof.Low2Body :=
  AuditTC.n44 (body1 hF hk hf hs) (AuditThmCofFinal.body2 hF hk hf hs)

theorem std (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    ThmCof.Std1Body ∧ ThmCof.Std2Body :=
  AuditTC.n47 (low hF hk hf hs).1 (low hF hk hf hs).2

/-- cor:parity, first sentence, internal form (`Par.ParBody`, x·L^{−3/2+η}), for μ and λ, without ShiuTau3. -/
theorem parMu (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Par.ParBody Par.mu :=
  AuditPA.n76 (AuditCramerFinal.cramerBody hF hk hf hs) (mobBody hF hk hf hs)

theorem parLam (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Par.ParBody Par.lam :=
  AuditPA.n77 (AuditCramerFinal.cramerBody hF hk hf hs) (mobBody hF hk hf hs)

/-- cor:parity, first sentence, printed form, for μ and λ, without ShiuTau3. -/
theorem parMuPi (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Par.ParPiBody Par.mu :=
  AuditPA.n78 Par.mu (AuditPA.n76 (AuditCramerFinal.cramerBody hF hk hf hs) (mobBody hF hk hf hs))

theorem parLamPi (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Par.ParPiBody Par.lam :=
  AuditPA.n78 Par.lam (AuditPA.n77 (AuditCramerFinal.cramerBody hF hk hf hs) (mobBody hF hk hf hs))

theorem parMuLittleO (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Par.LittleO Par.mu :=
  AuditPA.n80 Par.mu (parMuPi hF hk hf hs)

theorem parLamLittleO (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Par.LittleO Par.lam :=
  AuditPA.n80 Par.lam (parLamPi hF hk hf hs)

/-- The statement announced in [LWW] (line 64), written out, from the four engine inputs only. -/
theorem lww (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Mob.atInt Par.mu ((p : ℤ) + 2)‖ ≤
        ε * (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
  parMuLittleO hF hk hf hs 2 (by norm_num)

end AuditNoShiuFinal

example : NoShiu.Main = (EngineAsm.EngineBody → TypeI.TypeIBody → TypeI.ApBody → Rough.RoughABody →
    EngineAsm.VIn → Cof.CofBody) := rfl
example : Cof.Main = (EngineAsm.EngineBody → TypeI.TypeIBody → TypeI.ApBody → Rough.RoughABody →
    EngineAsm.VIn → Cof.ShiuTau3 → Cof.CofBody) := rfl
