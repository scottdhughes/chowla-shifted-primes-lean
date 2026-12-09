import ParPins

namespace ParPinPf8

theorem addOnePin : ParPins.AddOnePin := by
  intro d u hu
  have h := hu 1 1 (Nat.coprime_one_left 1)
  rw [mul_one] at h
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply] at hi
  simp only [Pi.zero_apply]
  omega

end ParPinPf8

