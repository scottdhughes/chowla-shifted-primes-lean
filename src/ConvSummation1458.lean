import SqEvalPlan
namespace ConvSummation1458
open Finset

theorem sum_multiples (m K : ℕ) (hm : 0 < m) (f : ℕ → ℝ) :
    (∑ N ∈ Icc 1 K, if m ∣ N then f (N/m) else 0) = ∑ n ∈ Icc 1 (K/m), f n := by
  classical
  rw [← sum_filter]
  apply sum_bij (fun N _ => N/m)
  · intro N hN
    obtain ⟨hI,hd⟩ := mem_filter.mp hN
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hlo hd) hm, Nat.div_le_div_right hhi⟩
  · intro N hN M hM he
    have hdN := (mem_filter.mp hN).2
    have hdM := (mem_filter.mp hM).2
    calc
      N = m*(N/m) := (Nat.mul_div_cancel' hdN).symm
      _ = m*(M/m) := by rw [he]
      _ = M := Nat.mul_div_cancel' hdM
  · intro n hn
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
    refine ⟨m*n, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm hlo, ?_⟩,dvd_mul_right m n⟩, ?_⟩
    · simpa [mul_comm] using (Nat.le_div_iff_mul_le hm).mp hhi
    · exact Nat.mul_div_right n hm
  · intro N hN; rfl

theorem sum_atom (X c : ℝ) (m : ℕ) (hm : 0 < m) :
    (∑ N ∈ Icc 1 ⌊X⌋₊, if m ∣ N then c * Sq.b (N/m) else 0) =
      c * SqEvalPlan.BB (X/(m:ℝ)) := by
  rw [sum_multiples m ⌊X⌋₊ hm (fun n => c * Sq.b n), ← mul_sum]
  unfold SqEvalPlan.BB
  rw [Nat.floor_div_natCast]

end ConvSummation1458
