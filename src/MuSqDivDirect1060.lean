import TwoPlan

namespace MuSqDivDirect1060
open Finset ArithmeticFunction

lemma floorRoot_one_iff (m : ℕ) : Nat.floorRoot 2 m = 1 ↔ Squarefree m := by
  constructor
  · intro h d hd
    apply Nat.isUnit_iff.mpr
    apply Nat.dvd_one.mp
    rw [← h, ← Nat.pow_dvd_iff_dvd_floorRoot]
    simpa only [pow_two] using hd
  · intro h
    apply Nat.isUnit_iff.mp
    exact h _ (by simpa only [pow_two] using (Nat.floorRoot_pow_dvd (n := 2) (a := m)))

lemma divisor_set (m : ℕ) (hm : 1 ≤ m) :
    (Icc 1 m).filter (fun d : ℕ => d^2 ∣ m) = (Nat.floorRoot 2 m).divisors := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hr0 : Nat.floorRoot 2 m ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hm0⟩
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · intro h
    exact ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp h.2, hr0⟩
  · rintro ⟨hd, _⟩
    have hsq : d^2 ∣ m := Nat.pow_dvd_iff_dvd_floorRoot.mpr hd
    have hd0 : d ≠ 0 := by
      intro h; subst d
      simp only [zero_pow (by decide : 2 ≠ 0), Nat.zero_dvd] at hsq
      exact hm0 hsq
    have hle := Nat.le_of_dvd (by omega : 0 < m) hsq
    exact ⟨⟨by omega, by nlinarith⟩, hsq⟩

theorem main : TwoPlan.MuSqDiv := by
  intro m hm
  rw [divisor_set m hm, ArithmeticFunction.moebius_sq,
    ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]
  simp only [floorRoot_one_iff]

end MuSqDivDirect1060
