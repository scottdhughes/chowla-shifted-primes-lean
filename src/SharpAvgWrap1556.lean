import SharpPlan
import SharpAvg1551

namespace SharpAvgWrap1556

theorem Q_eq (ν : ℤ) (x : ℝ) : SharpAvg1551.Q ν x = SharpPlan.Qset ν x := by
  classical
  ext q
  rw [SharpAvg1551.mem_Q]
  simp only [SharpPlan.Qset, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hlo, hhi⟩
    have hq := hp.two_le
    exact ⟨⟨by omega, by omega⟩, hp, hlo⟩
  · rintro ⟨⟨hq1, hqhi⟩, hp, hlo⟩
    exact ⟨hp, hlo, by omega⟩

theorem main : SharpPlan.Avg := by
  classical
  intro ν _hν
  obtain ⟨x1, hx1⟩ := SharpAvg1551.averaging ν
  refine ⟨x1, ?_⟩
  intro x hx a s hs
  have hs' : ∀ q ∈ SharpAvg1551.Q ν x, s q = 1 ∨ s q = -1 := by
    simpa only [Q_eq] using hs
  simpa only [Q_eq, SharpAvg1551.back, SharpPlan.shiftNat,
    SharpAvg1551.rootSet, SharpAvg1551.upper, SharpPlan.Mset] using hx1 x hx a s hs'

end SharpAvgWrap1556
