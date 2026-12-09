import TruncPlan
import CorePinsProof
import VsumPinsProof
import FactorialProof
import Legendre380
import Correction380
import CorrectionBoundProof
import FirstProof
import N20Main

/-! Draft proof of `TruncPlan.BandSum` from the mertens pack. Fresh namespace. -/

namespace TruncBandSumPf1211

open TruncPlan Finset

theorem first : MertensV3.First :=
  MertensV3.first_of (MertensV3.factorialBounds_of MertensV3.corePins)
    (MertensV3.legendreComparison_of (MertensV3.correctionPins_of MertensV3.corePins))
    (MertensV3.correctionBound_of (MertensV3.correctionPins_of MertensV3.corePins))

theorem bandSum : TruncPlan.BandSum := by
  obtain ⟨D, hD0, hD⟩ :=
    (MertensV3.Transfer.partialSummation MertensV3.corePins Band.vsumPins).2.2 first
  refine ⟨D, hD0, fun c X i hc hband hw => ?_⟩
  have hV : Dirty.Vb X i = Band.Vsum c (X.w i) := by
    unfold Dirty.Vb Dirty.P Band.Vsum
    rw [hband, Finset.filter_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    tauto
  rw [hV]
  have := (abs_le.mp (hD c hc (X.w i) hw)).2
  linarith

end TruncBandSumPf1211
