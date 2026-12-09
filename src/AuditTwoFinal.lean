import AuditTW
import AuditMS
import AuditMobFinal

/-!
Outside audit of Two (cor:two, the paper lines 163-168, proof 304-306). The four corollaries
from the named inputs only: `Mob.ChowBody` from `AuditMobFinal.chowBody` (thm:chowla, audited 2026-11-23),
`ArcsMS.MuPNT` from `AuditMS.n10 : ArcsMS.MuKF = KhaleZF → FordHurwitz → MuPNT` (majarcs audit), and SWIK as given.
-/

namespace AuditTwoFinal

theorem muPNT (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) : ArcsMS.MuPNT := AuditMS.n10 hk hf

theorem lam (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Two.PairBody Two.lam :=
  AuditTW.n37 (AuditMobFinal.chowBody hF hk hf hs hShiu)

theorem mu (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Two.PairBody Two.mu :=
  AuditTW.n41 (AuditMobFinal.chowBody hF hk hf hs hShiu)

theorem signLam (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Two.SignLamBody :=
  AuditTW.n46 (AuditMobFinal.chowBody hF hk hf hs hShiu) (muPNT hk hf)

theorem signMu (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Two.SignMuBody :=
  AuditTW.n56 (AuditMobFinal.chowBody hF hk hf hs hShiu) (muPNT hk hf) hs

end AuditTwoFinal
