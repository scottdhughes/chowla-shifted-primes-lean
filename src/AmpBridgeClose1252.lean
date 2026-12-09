import MobBridge1017
import AmpPartIProof
import AmpResults243

/-!
WMob. `MobPlan.AmpBridge` from unchanged pack proofs only:
`MobProbe1017.ampBridge_from_pack` (file MobBridge1017, mobcram pack; it takes `Amp.PartI`, `Amp.PartII`,
`Amp.PartIII` as hypotheses) applied to `Amp.partI_proof` (file AmpPartIProof) and `Amp.partII243`,
`Amp.partIII243` (file AmpResults243), all from the amp pack. No new mathematics; fresh namespace.
-/

namespace Fable1252Amp

theorem ampBridge : MobPlan.AmpBridge :=
  MobProbe1017.ampBridge_from_pack Amp.partI_proof Amp.partII243 Amp.partIII243

end Fable1252Amp
