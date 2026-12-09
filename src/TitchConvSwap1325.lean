import TitchPlan

namespace TitchConvSwap1325
open Finset Titch

lemma convolution_swap (B : ℕ) (f u : ℕ → ℂ) :
    (∑ N ∈ Icc 1 B, ∑ d ∈ N.divisors, f d * u (N / d)) =
      ∑ m ∈ Icc 1 B, u m * ∑ n ∈ Icc 1 (B / m), f n := by
  classical
  simp_rw [mul_sum]
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun p _ => (⟨p.1 / p.2, p.2⟩ : (m : ℕ) × ℕ))
  · intro p hp
    rcases mem_sigma.mp hp with ⟨hN, hd⟩
    rcases mem_Icc.mp hN with ⟨hN1, hNB⟩
    rcases Nat.mem_divisors.mp hd with ⟨hdN, hN0⟩
    have hd0 := Nat.pos_of_mem_divisors hd
    have hm0 := Nat.div_pos (Nat.le_of_dvd (by omega) hdN) hd0
    apply mem_sigma.mpr
    constructor
    · exact mem_Icc.mpr ⟨hm0, (Nat.div_le_self _ _).trans hNB⟩
    · apply mem_Icc.mpr
      refine ⟨hd0, (Nat.le_div_iff_mul_le hm0).mpr ?_⟩
      rwa [Nat.mul_comm, Nat.div_mul_cancel hdN]
  · intro p hp q hq he
    have hpd := (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
    have hqd := (Nat.mem_divisors.mp (mem_sigma.mp hq).2).1
    have h1 : p.1 / p.2 = q.1 / q.2 := congrArg Sigma.fst he
    have h2 : p.2 = q.2 := by
      have hh := congrArg (fun r : Sigma (fun _ : ℕ => ℕ) => r.2) he
      exact hh
    have h0 : p.1 = q.1 := by
      calc p.1 = p.1 / p.2 * p.2 := (Nat.div_mul_cancel hpd).symm
           _ = q.1 / q.2 * q.2 := by rw [h1, h2]
           _ = q.1 := Nat.div_mul_cancel hqd
    cases p; cases q
    simp_all
  · intro p hp
    rcases mem_sigma.mp hp with ⟨hm, hn⟩
    rcases mem_Icc.mp hm with ⟨hm1, hmB⟩
    rcases mem_Icc.mp hn with ⟨hn1, hnB⟩
    have hnmB : p.2 * p.1 ≤ B := (Nat.le_div_iff_mul_le hm1).mp hnB
    have hnm0 : 0 < p.2 * p.1 := Nat.mul_pos hn1 hm1
    refine ⟨⟨p.2 * p.1, p.2⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hnm0, hnmB⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hnm0.ne'⟩⟩, ?_⟩
    simpa only [Nat.mul_div_right _ hn1] using (Sigma.eta p)
  · intro p hp
    exact mul_comm _ _

theorem convSwap : TitchPlan.ConvSwap := by
  intro k u X
  simp_rw [Nat.floor_div_natCast]
  exact convolution_swap ⌊X⌋₊ (dk k) u

end TitchConvSwap1325
