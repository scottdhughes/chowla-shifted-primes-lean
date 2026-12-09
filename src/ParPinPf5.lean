import ParPins

namespace ParPinPf5

theorem lwPin : ParPins.LwPin := by
  intro w n
  unfold Cof2.Lw ArcsMS.RZ
  split_ifs with h
  · exact ⟨fun _ => mul_one _, fun h' => absurd h h'⟩
  · exact ⟨fun h' => absurd h' h, fun _ => mul_zero _⟩

end ParPinPf5

