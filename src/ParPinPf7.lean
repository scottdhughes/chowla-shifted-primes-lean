import ParPins

namespace ParPinPf7

theorem piPin : ParPins.PiPin := by
  intro x
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.one_lt.le, h⟩, hp⟩

end ParPinPf7

