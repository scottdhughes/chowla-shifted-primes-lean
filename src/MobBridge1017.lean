import MobAlgebra1017
import MobSquareBound1017

namespace MobProbe1017

/-- Exactly the frozen conjunction, with only the three permitted frozen pack statements as inputs. -/
theorem ampBridge_from_pack (hI : Amp.PartI) (hII : Amp.PartII) (hIII : Amp.PartIII) : MobPlan.AmpBridge := by
  exact ⟨part_i hI, part_ii hII, part_iii hIII, part_iv, part_v⟩


end MobProbe1017
