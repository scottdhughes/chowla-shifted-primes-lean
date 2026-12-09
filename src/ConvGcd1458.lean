import ConvBasics1458
namespace ConvGcd1458
open SqEvalPlan ConvBasics1458 Finset

theorem gcd_condition (ν : ℤ) (hν : ν ≠ 0) (N : ℕ) :
    Int.gcd ((N:ℤ)-ν) (2*ν) = 1 ↔
      (¬(2:ℤ) ∣ (N:ℤ)-ν) ∧ (∀ p ∈ oddP ν, ¬p ∣ N) := by
  rw [Int.gcd_eq_natAbs, ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro h
    constructor
    · intro h2
      have hleft : 2 ∣ ((N:ℤ)-ν).natAbs := Int.natCast_dvd.mp h2
      have hright : 2 ∣ (2*ν).natAbs := by
        rw [Int.natAbs_mul]; exact dvd_mul_right 2 ν.natAbs
      have := Nat.eq_one_of_dvd_coprimes h hleft hright
      omega
    · intro p hp hd
      obtain ⟨hpf,hne⟩ := mem_filter.mp hp
      obtain ⟨hprime,hdiv,h0⟩ := Nat.mem_primeFactors.mp hpf
      have hv : (p:ℤ) ∣ ν := Int.natCast_dvd.mpr hdiv
      have hleft : p ∣ ((N:ℤ)-ν).natAbs := Int.natCast_dvd.mp
        (dvd_sub (Int.natCast_dvd_natCast.mpr hd) hv)
      have hright : p ∣ (2*ν).natAbs := Int.natCast_dvd.mp (dvd_mul_of_dvd_right hv 2)
      have := Nat.eq_one_of_dvd_coprimes h hleft hright
      exact hprime.ne_one this
  · rintro ⟨h2,hodd⟩
    apply Nat.coprime_of_dvd
    intro p hp hleft hright
    have hl : (p:ℤ) ∣ (N:ℤ)-ν := Int.natCast_dvd.mpr hleft
    by_cases he : p = 2
    · subst p; exact h2 hl
    rw [Int.natAbs_mul] at hright
    change p ∣ 2 * ν.natAbs at hright
    have hv : p ∣ ν.natAbs := (hp.dvd_mul.mp hright).resolve_left (fun hh =>
      he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh))
    have hmem : p ∈ oddP ν := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hv,Int.natAbs_ne_zero.mpr hν⟩,he⟩
    apply hodd p hmem
    exact Int.natCast_dvd_natCast.mp ((dvd_sub_left (Int.natCast_dvd.mpr hv)).mp hl)

theorem parity_factor (ν : ℤ) (N : ℕ) :
    (∑ a ∈ range 2, eps2 ν a * (if 2 ^ a ∣ N then 1 else 0)) =
      if ¬ (2:ℤ) ∣ (N:ℤ)-ν then (1:ℝ) else 0 := by
  have hcast := Int.natCast_emod N 2
  have hsub := Int.sub_emod (N:ℤ) ν 2
  by_cases hν : ν % 2 = 0 <;> by_cases hN : 2 ∣ N
  · have hs : (2:ℤ) ∣ (N:ℤ)-ν := by
      rw [Int.dvd_iff_emod_eq_zero]
      have := Nat.mod_eq_zero_of_dvd hN
      omega
    simp [sum_range_succ, eps2, hν, hN, hs]
  · have hs : ¬(2:ℤ) ∣ (N:ℤ)-ν := by
      rw [Int.dvd_iff_emod_eq_zero]
      have : N % 2 ≠ 0 := mt Nat.dvd_of_mod_eq_zero hN
      omega
    simp [sum_range_succ, eps2, hν, hN, hs]
  · have hs : ¬(2:ℤ) ∣ (N:ℤ)-ν := by
      rw [Int.dvd_iff_emod_eq_zero]
      have := Nat.mod_eq_zero_of_dvd hN
      omega
    simp [sum_range_succ, eps2, hν, hN, hs]
  · have hs : (2:ℤ) ∣ (N:ℤ)-ν := by
      rw [Int.dvd_iff_emod_eq_zero]
      have : N % 2 ≠ 0 := mt Nat.dvd_of_mod_eq_zero hN
      omega
    simp [sum_range_succ, eps2, hν, hN, hs]
end ConvGcd1458
