import SqMarkedParity1434
import SqMarkedReindex1434

namespace SqMarked1434
open Finset Classical
set_option maxHeartbeats 800000

lemma mask_change (ν : ℤ) (a n : ℕ) (ha : 0 < a)
    (hcop : Nat.Coprime a (2*ν.natAbs)) (hn : 0 ≤ (n : ℤ)+ν) :
    (Nat.Coprime n (2*ν.natAbs) ∧ a ∣ ((n : ℤ)+ν).toNat) ↔
      (a*d ν ∣ ((n : ℤ)+ν).toNat ∧ Nat.Coprime (((n : ℤ)+ν).toNat/(a*d ν)) (D ν)) := by
  let N := ((n : ℤ)+ν).toNat
  have hN : (N : ℤ) = (n : ℤ)+ν := Int.toNat_of_nonneg hn
  have had : 0 < a*d ν := Nat.mul_pos ha (d_pos ν)
  constructor
  · rintro ⟨hc,hd⟩
    let h := N/a
    have heq : N = a*h := (Nat.mul_div_cancel' hd).symm
    have hrel : (n : ℤ)+ν = (a*h : ℕ) := by rw [← heq,hN]
    obtain ⟨hdh,hco⟩ := (coprime_shift ν a h n hcop hrel).mp hc
    have heq2 : N = (a*d ν)*(h/d ν) := by
      calc N = a*h := heq
        _ = a*(d ν*(h/d ν)) := congrArg (fun z => a*z) (Nat.mul_div_cancel' hdh).symm
        _ = _ := by ring
    have hdiv : N/(a*d ν) = h/d ν := by rw [heq2]; exact Nat.mul_div_cancel_left _ had
    refine ⟨⟨h/d ν,heq2⟩,?_⟩
    change Nat.Coprime (N/(a*d ν)) (D ν)
    rw [hdiv]
    exact hco
  · rintro ⟨hd,hco⟩
    let m := N/(a*d ν)
    have heq : N = a*(d ν*m) := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' hd]
    have hrel : (n : ℤ)+ν = (a*(d ν*m) : ℕ) := by rw [← heq,hN]
    have hrhs : d ν ∣ d ν*m ∧ Nat.Coprime (d ν*m/d ν) (D ν) := by
      refine ⟨dvd_mul_right _ _,?_⟩
      simpa only [Nat.mul_div_cancel_left m (d_pos ν)] using hco
    exact ⟨(coprime_shift ν a (d ν*m) n hcop hrel).mpr hrhs,⟨d ν*m,heq⟩⟩

lemma inner_reindex (A B a : ℕ) (ν : ℤ) (ha : 0 < a) (hAB : A ≤ B)
    (hA : 0 ≤ (A : ℤ)+ν) (hcop : Nat.Coprime a (2*ν.natAbs)) (γ f : ℕ → ℂ) :
    (∑ n ∈ (Ioc A B).filter (fun (n : ℕ) => Nat.Coprime n (2*ν.natAbs) ∧ a ∣ ((n : ℤ)+ν).toNat),
      γ (((n : ℤ)+ν).toNat/a) * f ((n : ℤ)+ν).toNat) =
    ∑ m ∈ (Ioc (((A : ℤ)+ν).toNat/(a*d ν)) (((B : ℤ)+ν).toNat/(a*d ν))).filter
      (fun m => Nat.Coprime m (D ν)), γ (d ν*m) * f (a*d ν*m) := by
  have had : 0 < a*d ν := Nat.mul_pos ha (d_pos ν)
  have hfilter : (Ioc A B).filter (fun (n : ℕ) => Nat.Coprime n (2*ν.natAbs) ∧ a ∣ ((n : ℤ)+ν).toNat) =
      (Ioc A B).filter (fun (n : ℕ) => a*d ν ∣ ((n : ℤ)+ν).toNat ∧ Nat.Coprime (((n : ℤ)+ν).toNat/(a*d ν)) (D ν)) := by
    apply filter_congr
    intro n hn
    exact mask_change ν a n ha hcop (by have := (mem_Ioc.mp hn).1; omega)
  rw [hfilter]
  calc
    _ = (∑ n ∈ (Ioc A B).filter (fun (n : ℕ) => a*d ν ∣ ((n : ℤ)+ν).toNat ∧ Nat.Coprime (((n : ℤ)+ν).toNat/(a*d ν)) (D ν)),
        γ (d ν*(((n : ℤ)+ν).toNat/(a*d ν))) * f (a*d ν*(((n : ℤ)+ν).toNat/(a*d ν)))) := by
      apply sum_congr rfl
      intro n hn
      have hd := (mem_filter.mp hn).2.1
      have hN : ((n : ℤ)+ν).toNat = a*(d ν*(((n : ℤ)+ν).toNat/(a*d ν))) := by
        rw [← Nat.mul_assoc,Nat.mul_div_cancel' hd]
      have hdiv : ((n : ℤ)+ν).toNat/a = d ν*(((n : ℤ)+ν).toNat/(a*d ν)) := by
        conv_lhs => rw [hN]
        exact Nat.mul_div_cancel_left _ ha
      rw [hdiv,Nat.mul_div_cancel' hd]
    _ = (∑ m ∈ (Ioc (((A : ℤ)+ν).toNat/(a*d ν)) (((B : ℤ)+ν).toNat/(a*d ν))).filter
        (fun m : ℕ => Nat.Coprime m (D ν)), γ (d ν*m) * f (a*d ν*m)) :=
      by
        convert shift_reindex A B (a*d ν) ν had hAB hA (fun m => Nat.Coprime m (D ν))
          (fun m => γ (d ν*m) * f (a*d ν*m)) using 1
        all_goals
          apply sum_congr
          · ext z
            simp only [mem_filter]
          · intro z hz
            rfl

end SqMarked1434
