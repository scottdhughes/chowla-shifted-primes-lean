import ParPins

namespace ParPinPf2

theorem atIntPin : ParPins.AtIntPin := by
  intro h m
  unfold Mob.atInt
  split_ifs with hm
  · exact ⟨fun h0 => absurd hm (not_lt.mpr h0), fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun h1 => absurd (lt_of_lt_of_le zero_lt_one h1) hm⟩

end ParPinPf2

