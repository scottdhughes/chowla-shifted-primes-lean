import OwnerPar2Hyps
import OwnerBVBridge
import AuditFundLemma
import OwnerModuliHyps

/-! Audit composition for Parity2, with the target as a variable: once `Par2.Main` is closed, the second
sentence of cor:parity follows from the four literature inputs of the chain and nothing else. -/

namespace OwnerPar2Final

/-- The five sieve-side hypotheses are theorems here; only `Par2.MuRoughIn` is left. -/
theorem of_muRoughIn (h : Par2.Main) : Par2.MuRoughIn → Par2.Body :=
  h OwnerBVBridge.bvIn AuditFundLemma.lower AuditFundLemma.upper OwnerModuliHyps.dyadicIn OwnerModuliHyps.bandEst

/-- The second sentence of cor:parity from the chain's four literature inputs. -/
theorem final (h : Par2.Main) (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz)
    (hs : ArcsMS.SWIK) : Par2.Body :=
  of_muRoughIn h (OwnerPar2Hyps.muRoughIn hF hk hf hs)

end OwnerPar2Final
