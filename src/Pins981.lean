import TypeIShared972

/-! Proof of the frozen statement CofTypeIShared972.Pins (node n112): the twelve boundary
 values of the shared Type I definitions. Fresh namespace; no frozen definition restated. -/
open CofTypeI959 CofTypeIAssembly972

namespace Gate981Pins

theorem pins : CofTypeIShared972.Pins := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨le_refl 1, by simp [ArcsAL.sPart]⟩
  · exact fun h => absurd h.1 (by norm_num)
  · intro g; simp [W]
  · intro g; simp [truncated]
  · simp [pairSum, CofPlan.aU, CofPlan.muLe, CofPlan.mu, ArcsMS.RZ]
  · simp [pairCorrection, CofPlan.aU, CofPlan.muLe, CofPlan.mu, ArcsMS.RZ]
  · simp [cutoff]
  · simp [lower]
  · norm_num [upper]
  · simp [badModulus]
  · exact ⟨le_refl 1, by simp⟩
  · intro h
    have h2 := h.2 2 (by simp [Nat.Prime.primeFactors Nat.prime_two])
    norm_num at h2

end Gate981Pins
