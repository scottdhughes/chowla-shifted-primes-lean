import ParPins

namespace ParPinPf4

theorem rz_mul (w : ℝ) (m n : ℕ) (hmn : Nat.Coprime m n) :
    ArcsMS.RZ w (m * n) = ArcsMS.RZ w m * ArcsMS.RZ w n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hn : n = 1 := by simpa using hmn
    subst hn
    simp [ArcsMS.RZ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm1 : m = 1 := by simpa using hmn
    subst hm1
    simp [ArcsMS.RZ]
  unfold ArcsMS.RZ
  rw [Nat.primeFactors_mul hm.ne' hn.ne']
  by_cases hA : ∀ p ∈ m.primeFactors, w < (p : ℝ) <;>
    by_cases hB : ∀ p ∈ n.primeFactors, w < (p : ℝ)
  · rw [ite_eq_left (Finset.forall_mem_union.mpr ⟨hA, hB⟩), ite_eq_left hA, ite_eq_left hB, mul_one]
  · rw [ite_eq_right (fun h => hB (Finset.forall_mem_union.mp h).2), ite_eq_left hA, ite_eq_right hB,
      mul_zero]
  · rw [ite_eq_right (fun h => hA (Finset.forall_mem_union.mp h).1), ite_eq_right hA, zero_mul]
  · rw [ite_eq_right (fun h => hA (Finset.forall_mem_union.mp h).1), ite_eq_right hA, zero_mul]

theorem rzPin : ParPins.RZPin := by
  intro w
  refine ⟨?_, ?_, ?_⟩
  · simp [ArcsMS.RZ]
  · intro m n hmn
    show ((ArcsMS.RZ w (m * n) : ℝ) : ℂ) = ((ArcsMS.RZ w m : ℝ) : ℂ) * ((ArcsMS.RZ w n : ℝ) : ℂ)
    rw [rz_mul w m n hmn]
    push_cast
    ring
  · intro n
    show ‖((ArcsMS.RZ w n : ℝ) : ℂ)‖ ≤ 1
    unfold ArcsMS.RZ
    split_ifs <;> simp

end ParPinPf4

