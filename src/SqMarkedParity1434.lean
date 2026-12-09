import SqMarkedArith1434

namespace SqMarked1434
open Finset Classical
set_option maxHeartbeats 800000

noncomputable def d (ν : ℤ) : ℕ := if Even ν then 1 else 2
noncomputable def D (ν : ℤ) : ℕ := if Even ν then 2*ν.natAbs else ν.natAbs

lemma d_pos (ν : ℤ) : 0 < d ν := by unfold d; split_ifs <;> norm_num
lemma d_le_two (ν : ℤ) : d ν ≤ 2 := by unfold d; split_ifs <;> norm_num
lemma D_dvd (ν : ℤ) : D ν ∣ Cof2Plan.M0 1 ν := by
  unfold D Cof2Plan.M0
  split_ifs <;> simp

lemma coprime_shift (ν : ℤ) (a h n : ℕ) (ha : Nat.Coprime a (2*ν.natAbs))
    (hrel : (n : ℤ) + ν = (a*h : ℕ)) :
    Nat.Coprime n (2*ν.natAbs) ↔ d ν ∣ h ∧ Nat.Coprime (h/d ν) (D ν) := by
  have haV : Nat.Coprime a ν.natAbs := (Nat.coprime_mul_iff_right.mp ha).2
  have ha2 : Odd a := (Nat.coprime_mul_iff_right.mp ha).1.odd_of_right
  have hgcd : Nat.gcd n ν.natAbs = Nat.gcd (a*h) ν.natAbs := by
    have he := Int.gcd_add_self_left ν (n : ℤ)
    rw [hrel] at he
    simpa only [Int.gcd_def, Int.natAbs_natCast] using he.symm
  have hv : Nat.Coprime n ν.natAbs ↔ Nat.Coprime h ν.natAbs := by
    change Nat.gcd n ν.natAbs = 1 ↔ _
    rw [hgcd]
    change Nat.Coprime (a*h) ν.natAbs ↔ _
    rw [Nat.coprime_mul_iff_left]
    exact ⟨And.right,fun hh => ⟨haV,hh⟩⟩
  have hpar : (((n : ℤ) % 2) + ν % 2) % 2 = (h : ℤ) % 2 := by
    have he := congrArg (fun z : ℤ => z % 2) hrel
    have ha2' : (a : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp ha2
    simp only [Int.add_emod, Int.natCast_mul, Int.mul_emod, ha2', one_mul, Int.emod_emod] at he
    simpa only [Int.emod_emod] using he
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, hv]
  by_cases he : Even ν
  · have hν2 : ν % 2 = 0 := Int.even_iff.mp he
    have hnOdd : Odd n ↔ Odd h := by
      rw [Nat.odd_iff,Nat.odd_iff]
      have hn := Nat.mod_lt n (by norm_num : (0 : ℕ) < 2)
      have hh := Nat.mod_lt h (by norm_num : (0 : ℕ) < 2)
      norm_cast at hpar
      omega
    simp only [d,D,he,ite_true,Nat.one_dvd,Nat.div_one,true_and]
    rw [Nat.coprime_mul_iff_right,Nat.coprime_two_right,hnOdd]
  · have hν2 : ν % 2 = 1 := Int.odd_iff.mp (Int.not_even_iff_odd.mp he)
    have hnOdd : Odd n ↔ Even h := by
      rw [Nat.odd_iff,Nat.even_iff]
      omega
    have hVodd : Odd ν.natAbs := Int.natAbs_odd.mpr (Int.not_even_iff_odd.mp he)
    have h2V : Nat.Coprime 2 ν.natAbs := hVodd.coprime_two_left
    simp only [d,D,he,ite_false]
    rw [hnOdd,even_iff_two_dvd]
    constructor
    · rintro ⟨hh,hco⟩
      refine ⟨hh,?_⟩
      have heq : h = 2*(h/2) := (Nat.mul_div_cancel' hh).symm
      rw [heq,Nat.coprime_mul_iff_left] at hco
      exact hco.2
    · rintro ⟨hh,hco⟩
      refine ⟨hh,?_⟩
      rw [show h = 2*(h/2) from (Nat.mul_div_cancel' hh).symm,Nat.coprime_mul_iff_left]
      exact ⟨h2V,hco⟩

lemma b_d_mul (ν : ℤ) (m : ℕ) : Sq.b (d ν*m) = Sq.b m := by
  unfold d
  split_ifs
  · simp
  · exact b_two_mul m

end SqMarked1434
