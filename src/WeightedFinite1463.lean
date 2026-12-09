import SqEvalPlan
import OwnerSqModelPins

namespace WeightedFinite1463
open Finset SqEvalPlan

noncomputable def V (ν : ℤ) : ℝ :=
  ∏ p ∈ (2 * ν.natAbs).primeFactors, (p : ℝ) / ((p : ℝ) - 1)

theorem vw_one_bound (ν : ℤ) (hν : ν ≠ 0) (w : ℝ) :
    0 ≤ SqModel.vw ν w 1 ∧ SqModel.vw ν w 1 ≤ V ν := by
  classical
  refine ⟨(OwnerSqModelPins.vwBounds ν w 1).1, ?_⟩
  let P := (Icc 1 ⌊w⌋₊).filter Nat.Prime
  have hM : 2 * ν.natAbs ≠ 0 := mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hν)
  have hsplit : (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬p ∣ 2 * ν.natAbs ∧ ¬p ∣ 1) =
      P.filter (fun p => ¬p ∣ 2 * ν.natAbs) := by
    ext p
    simp only [P, mem_filter, and_assoc]
    constructor
    · tauto
    · rintro ⟨hi,hp,hd⟩
      exact ⟨hi,hp,hd,fun h => hp.not_dvd_one h⟩
  unfold SqModel.vw Rough.cZ
  rw [hsplit]
  change (∏ p ∈ P, (p : ℝ) / ((p : ℝ)-1)) *
    (∏ p ∈ P.filter (fun p => ¬p ∣ 2 * ν.natAbs), (1-1/((p : ℝ)-1))) ≤ V ν
  rw [prod_filter (fun p : ℕ => ¬p ∣ 2 * ν.natAbs), ← prod_mul_distrib]
  have hprod : ∏ p ∈ P, (p : ℝ) / ((p : ℝ)-1) *
      (if ¬p ∣ 2 * ν.natAbs then 1-1/((p : ℝ)-1) else 1) ≤
      ∏ p ∈ P, if p ∣ 2 * ν.natAbs then (p : ℝ)/((p : ℝ)-1) else 1 := by
    apply prod_le_prod₀
    · intro p hp
      have hpr := (mem_filter.mp hp).2
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hf : 0 ≤ 1-1/((p:ℝ)-1) := by
        have := (div_le_one (by linarith : 0 < (p : ℝ)-1)).2 (by linarith : (1 : ℝ) ≤ p-1)
        linarith
      have hv : 0 ≤ (p:ℝ)/((p:ℝ)-1) := div_nonneg (by positivity) (by linarith)
      split_ifs <;> exact mul_nonneg hv (by positivity)
    · intro p hp
      have hpr := (mem_filter.mp hp).2
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hz : (p : ℝ)-1 ≠ 0 := by linarith
      by_cases hd : p ∣ 2 * ν.natAbs
      · simp [hd]
      · simp only [hd, not_false_eq_true, if_true, if_false]
        apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hz)).mp
        have hid : ((p : ℝ) / (p-1) * (1-1/(p-1))) * (p-1)^2 = p*(p-2) := by
          field_simp
          <;> ring
        rw [hid]
        nlinarith
  refine hprod.trans ?_
  rw [← prod_filter]
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,hM⟩
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.two_le
    exact div_nonneg (by positivity) (by linarith)
  · intro p hp _
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact (le_div_iff₀ (by linarith : 0 < (p : ℝ)-1)).2 (by linarith)

theorem b_bridge (ν : ℤ) (p : ℕ) :
    Mob.atInt SqModel.bC ((p : ℤ)+ν) = ((bAt ν p : ℝ) : ℂ) := by
  unfold Mob.atInt SqModel.bC bAt
  split_ifs <;> simp

noncomputable def H (ν : ℤ) (w : ℝ) (z : ℤ) : ℝ :=
  ∑ N ∈ Icc 1 z.toNat, g ν w N

theorem H_step (ν : ℤ) (w : ℝ) (z : ℤ) :
    H ν w (z+1) = H ν w z + if 0 < z+1 then g ν w (z+1).toNat else 0 := by
  by_cases hz : 0 ≤ z
  · have he : (z+1).toNat = z.toNat+1 := by omega
    have hp : 0 < z+1 := by omega
    simp only [H, he, if_pos hp]
    exact sum_Icc_succ_top (by omega) _
  · have hz0 : z.toNat = 0 := by omega
    have hz1 : (z+1).toNat = 0 := by omega
    have hp : ¬0 < z+1 := by omega
    simp [H,hz0,hz1,hp]

theorem model_term (ν : ℤ) (w : ℝ) (n : ℕ) :
    (if Nat.Coprime n (2*ν.natAbs) then Mob.atInt (SqModel.bv ν w) ((n:ℤ)+ν) else 0) =
      ((SqModel.vw ν w 1 * (if 0 < (n:ℤ)+ν then g ν w ((n:ℤ)+ν).toNat else 0) : ℝ) : ℂ) := by
  classical
  by_cases hp : 0 < (n:ℤ)+ν
  · have hN : 1 ≤ ((n:ℤ)+ν).toNat := by omega
    have hz : (((n:ℤ)+ν).toNat : ℤ) = (n:ℤ)+ν := Int.toNat_of_nonneg (by omega)
    have hg : Int.gcd ((((n:ℤ)+ν).toNat : ℤ)-ν) (2*ν) = Nat.gcd n (2*ν.natAbs) := by
      rw [hz]
      simp [Int.gcd_def,Int.natAbs_mul]
    have hv := OwnerSqModelPins.vwFactor ν w _ hN
    change SqModel.vw ν w _ = SqModel.vw ν w 1 * hw ν w _ at hv
    unfold Mob.atInt SqModel.bv g
    simp only [if_pos hp,hg,hv]
    by_cases hc : Nat.Coprime n (2*ν.natAbs)
    · have hc' : Nat.gcd n (2*ν.natAbs) = 1 := hc
      simp only [hc,hc',ite_true,mul_one]
      push_cast
      simp_all only [mul_comm,ite_true]
      rw [if_pos hc]
      ring
    · have hc' : Nat.gcd n (2*ν.natAbs) ≠ 1 := hc
      simp [hc,hc']
  · simp [Mob.atInt,hp]

theorem model_sum (ν : ℤ) (w : ℝ) (k : ℕ) :
    (∑ n ∈ (Icc 1 k).filter (fun n => Nat.Coprime n (2*ν.natAbs)),
      Mob.atInt (SqModel.bv ν w) ((n:ℤ)+ν)) =
      ((SqModel.vw ν w 1 * (H ν w ((k:ℤ)+ν) - H ν w ν) : ℝ) : ℂ) := by
  classical
  rw [sum_filter]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega),ih,model_term]
    have he : ((k+1:ℕ):ℤ)+ν = ((k:ℤ)+ν)+1 := by push_cast; ring
    rw [he,H_step]
    push_cast
    ring


theorem H_eq_GG (ν : ℤ) (w : ℝ) (z : ℤ) : H ν w z = GG ν w (z : ℝ) := by
  unfold H GG
  rw [← Int.floor_toNat, Int.floor_intCast]

noncomputable def W (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors, (|((p:ℝ)-1)/((p:ℝ)-2)|+1)

noncomputable def D (ν : ℤ) : ℝ := ∑ N ∈ Icc 1 ν.toNat, W N

theorem g_bound (ν : ℤ) (w : ℝ) (N : ℕ) : |g ν w N| ≤ W N := by
  classical
  have hwb : |hw ν w N| ≤ W N := by
    unfold hw
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ w ∧ ¬p ∣ 2*ν.natAbs),
          (|((p:ℝ)-1)/((p:ℝ)-2)|+1) := prod_le_prod₀ (by intros; positivity) (by intros; linarith)
      _ ≤ W N := prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _)
          (by intros; positivity) (by intro p _ _; have := abs_nonneg (((p:ℝ)-1)/((p:ℝ)-2)); linarith)
  have hW : 0 ≤ W N := by unfold W; exact prod_nonneg (by intros; positivity)
  unfold g Sq.b
  split_ifs <;> first | simpa using hwb | simpa using hW

theorem H_bound (ν : ℤ) (w : ℝ) : |H ν w ν| ≤ D ν := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun N _ => g_bound ν w N))

end WeightedFinite1463
