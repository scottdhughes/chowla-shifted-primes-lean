import SqModelPlan

namespace SqMarked1434
open Finset Classical
set_option maxHeartbeats 800000

lemma shift_reindex (A B e : ℕ) (ν : ℤ) (he : 0 < e) (hAB : A ≤ B)
    (hA : 0 ≤ (A : ℤ) + ν) (pred : ℕ → Prop) (f : ℕ → ℂ) :
    ∑ n ∈ (Ioc A B).filter (fun n : ℕ => e ∣ ((n : ℤ)+ν).toNat ∧ pred (((n : ℤ)+ν).toNat/e)),
      f (((n : ℤ)+ν).toNat/e) =
    ∑ m ∈ (Ioc (((A : ℤ)+ν).toNat/e) (((B : ℤ)+ν).toNat/e)).filter pred, f m := by
  let lo := ((A : ℤ)+ν).toNat
  let hi := ((B : ℤ)+ν).toNat
  have hlo : (lo : ℤ) = (A : ℤ)+ν := Int.toNat_of_nonneg hA
  have hhi : (hi : ℤ) = (B : ℤ)+ν := Int.toNat_of_nonneg (by omega)
  apply sum_bij (fun (n : ℕ) _ => ((n : ℤ)+ν).toNat/e)
  · intro n hn
    obtain ⟨hn,hd,hpred⟩ := mem_filter.mp hn
    obtain ⟨hnA,hnB⟩ := mem_Ioc.mp hn
    have hpos : 0 ≤ (n : ℤ)+ν := by omega
    have hN : (((n : ℤ)+ν).toNat : ℤ) = (n : ℤ)+ν := Int.toNat_of_nonneg hpos
    have hmul : e * (((n : ℤ)+ν).toNat/e) = ((n : ℤ)+ν).toNat := Nat.mul_div_cancel' hd
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨?_,?_⟩,hpred⟩
    · apply (Nat.div_lt_iff_lt_mul he).mpr
      rw [Nat.mul_comm,hmul]
      exact_mod_cast (show (lo : ℤ) < (((n : ℤ)+ν).toNat : ℤ) by omega)
    · apply (Nat.le_div_iff_mul_le he).mpr
      rw [Nat.mul_comm,hmul]
      exact_mod_cast (show (((n : ℤ)+ν).toNat : ℤ) ≤ (hi : ℤ) by omega)
  · intro n1 hn1 n2 hn2 heq
    obtain ⟨hn1,hd1,_⟩ := mem_filter.mp hn1
    obtain ⟨hn2,hd2,_⟩ := mem_filter.mp hn2
    have h1 : (((n1 : ℤ)+ν).toNat : ℤ) = (n1 : ℤ)+ν := Int.toNat_of_nonneg (by have := (mem_Ioc.mp hn1).1; omega)
    have h2 : (((n2 : ℤ)+ν).toNat : ℤ) = (n2 : ℤ)+ν := Int.toNat_of_nonneg (by have := (mem_Ioc.mp hn2).1; omega)
    have hm1 := Nat.mul_div_cancel' hd1
    have hm2 := Nat.mul_div_cancel' hd2
    have hN : ((n1 : ℤ)+ν).toNat = ((n2 : ℤ)+ν).toNat := by rw [← hm1,← hm2,heq]
    omega
  · intro m hm
    obtain ⟨hm,hpred⟩ := mem_filter.mp hm
    obtain ⟨hmlo,hmhi⟩ := mem_Ioc.mp hm
    have hlow : lo < e*m := by
      have := (Nat.div_lt_iff_lt_mul he).mp hmlo
      simpa [Nat.mul_comm] using this
    have hhigh : e*m ≤ hi := by
      have := (Nat.le_div_iff_mul_le he).mp hmhi
      simpa [Nat.mul_comm] using this
    let n := (((e*m : ℕ) : ℤ)-ν).toNat
    have hn : (n : ℤ) = ((e*m : ℕ) : ℤ)-ν := Int.toNat_of_nonneg (by
      have hl : (lo : ℤ) < (e*m : ℕ) := by exact_mod_cast hlow
      omega)
    have hN : ((n : ℤ)+ν).toNat = e*m := by rw [hn,sub_add_cancel]; norm_cast
    have hdiv : ((n : ℤ)+ν).toNat/e = m := by rw [hN]; exact Nat.mul_div_cancel_left m he
    refine ⟨n,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_,?_⟩,hdiv⟩
    · have hl : (lo : ℤ) < (e*m : ℕ) := by exact_mod_cast hlow
      omega
    · have hh : ((e*m : ℕ) : ℤ) ≤ hi := by exact_mod_cast hhigh
      omega
    · rw [hN]; exact dvd_mul_right e m
    · rw [hdiv]; exact hpred
  · intro n hn; rfl

end SqMarked1434
