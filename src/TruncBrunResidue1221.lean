import TruncPlan

namespace TruncBrunResiduePf1221

open Finset

noncomputable def sieve (fa : ℕ) (ν : ℤ) (u : ℝ) (p : ℕ) : Finset ℕ := by
  classical
  exact if p.Prime ∧ (p : ℝ) ≤ u ∧ ¬p ∣ fa*ν.natAbs then {(ν % (p : ℤ)).toNat} else ∅

 theorem affine_pos {fa n : ℕ} {ν : ℤ} {x : ℝ} (hfa : 1 ≤ fa) (hx : 3 ≤ x)
    (hv : |(ν : ℝ)| ≤ x) (hn : n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊) :
    0 < (fa : ℤ)*(n : ℤ)+ν := by
  have hn1 : x < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp hn).1
  have ha : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
  have hreal : 0 < (fa : ℝ)*(n : ℝ)+(ν : ℝ) := by nlinarith [neg_abs_le (ν : ℝ)]
  exact_mod_cast hreal

 theorem residue_range {fa p : ℕ} {ν : ℤ} (hp : p.Prime) (hbad : ¬p ∣ fa*ν.natAbs) :
    (ν % (p : ℤ)).toNat ∈ Ioo 0 p := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hr0 : 0 ≤ ν % (p : ℤ) := Int.emod_nonneg _ hp0.ne'
  have hrp : ν % (p : ℤ) < p := Int.emod_lt_of_pos _ hp0
  have hν : ¬ (p : ℤ) ∣ ν := by
    intro hd
    apply hbad
    have hd' : p ∣ ν.natAbs := by
      exact_mod_cast (Int.dvd_natAbs.mpr hd)
    exact dvd_mul_of_dvd_right hd' fa
  have hrne : ν % (p : ℤ) ≠ 0 := by simpa only [Int.dvd_iff_emod_eq_zero] using hν
  rw [mem_Ioo]
  omega

 theorem sieve_guard (fa : ℕ) (ν : ℤ) (u : ℝ) :
    ∀ p : ℕ, p.Prime → sieve fa ν u p ⊆ Ioo 0 p ∧ (sieve fa ν u p).card ≤ 1 := by
  classical
  intro p hp
  unfold sieve
  split_ifs with h
  · simpa using residue_range hp h.2.2
  · simp

 theorem sieve_empty {fa p : ℕ} {ν : ℤ} {u x : ℝ} (hux : u ≤ x) (hxp : x < (p : ℝ)) :
    sieve fa ν u p = ∅ := by
  classical
  simp [sieve, not_le.mpr (hux.trans_lt hxp)]

 theorem avoid_residue {fa n p : ℕ} {ν : ℤ} (hp : p.Prime) (hbad : ¬p ∣ fa*ν.natAbs)
    (hpn : ¬p ∣ n) (hm : 0 ≤ (fa : ℤ)*(n : ℤ)+ν) :
    ((fa : ℤ)*(n : ℤ)+ν).toNat % p ≠ (ν % (p : ℤ)).toNat := by
  intro heq
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hmod : ((fa : ℤ)*(n : ℤ)+ν) % (p : ℤ) = ν % (p : ℤ) := by
    have h := congrArg (fun z : ℕ => (z : ℤ)) heq
    simpa only [Int.natCast_mod, Int.toNat_of_nonneg hm,
      Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')] using h
  have hd : (p : ℤ) ∣ (fa : ℤ)*(n : ℤ) := by
    have h := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
    simpa only [add_sub_cancel_right] using h
  have hd' : p ∣ fa*n := by exact_mod_cast hd
  rcases hp.dvd_mul.mp hd' with hpa | hpn'
  · exact hbad (dvd_mul_of_dvd_left hpa _)
  · exact hpn hpn'

 theorem avoid_sieve {fa n : ℕ} {ν : ℤ} {u : ℝ}
    (hm : 0 ≤ (fa : ℤ)*(n : ℤ)+ν)
    (hrough : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ u → ¬p ∣ n) :
    ∀ p : ℕ, p.Prime → ((fa : ℤ)*(n : ℤ)+ν).toNat % p ∉ sieve fa ν u p := by
  classical
  intro p hp
  unfold sieve
  split_ifs with h
  · simpa only [mem_singleton] using avoid_residue hp h.2.2 (hrough p hp h.2.1) hm
  · simp

 theorem bad_mass {fa : ℕ} {ν : ℤ} (hfa : 1 ≤ fa) (hν : ν ≠ 0) (u : ℝ) :
    ∑ p ∈ ((Icc 1 ⌊u⌋₊).filter Nat.Prime).filter (fun p => p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ) ≤
      ∑ p ∈ (fa*ν.natAbs).primeFactors, (1 : ℝ)/(p : ℝ) := by
  classical
  have hM : fa*ν.natAbs ≠ 0 := mul_ne_zero (by omega) (by simpa using hν)
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rcases mem_filter.mp hp with ⟨hp,hd⟩
    exact (mem_filter.mp hp).2.mem_primeFactors hd hM
  · intro p hp hnot
    positivity

 theorem exponent_split (fa : ℕ) (ν : ℤ) {u x : ℝ} (hu0 : 0 ≤ u) (hux : u ≤ x) (F : ℕ → ℝ) :
    ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (F p - ((sieve fa ν u p).card : ℝ))/(p : ℝ) =
      (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F p/(p : ℝ)) -
        (∑ p ∈ ((Icc 1 ⌊u⌋₊).filter Nat.Prime).filter (fun p => ¬p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ)) := by
  classical
  let P := (Icc 1 ⌊x⌋₊).filter Nat.Prime
  let Q := ((Icc 1 ⌊u⌋₊).filter Nat.Prime).filter (fun p => ¬p ∣ fa*ν.natAbs)
  have hQP : Q ⊆ P := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hp,hbad⟩
    rcases mem_filter.mp hp with ⟨hp,hpr⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp).1,
      (mem_Icc.mp hp).2.trans (Nat.floor_mono hux)⟩,hpr⟩
  have hcard : ∑ p ∈ P, ((sieve fa ν u p).card : ℝ)/(p : ℝ) = ∑ p ∈ Q, (1 : ℝ)/(p : ℝ) := by
    calc _ = ∑ p ∈ P, if p ∈ Q then (1 : ℝ)/(p : ℝ) else 0 := by
            apply sum_congr rfl
            intro p hp
            have hpr := (mem_filter.mp hp).2
            have hq : p ∈ Q ↔ (p : ℝ) ≤ u ∧ ¬p ∣ fa*ν.natAbs := by
              simp only [Q, mem_filter, mem_Icc]
              rw [Nat.le_floor_iff hu0]
              simp [hpr, hpr.one_le]
            simp only [sieve]
            by_cases h : (p : ℝ) ≤ u ∧ ¬p ∣ fa*ν.natAbs
            · simp [hpr,h.1,h.2,hq.mpr h]
            · simp [hpr,h,show p ∉ Q from mt hq.mp h]
      _ = ∑ p ∈ P.filter (fun p => p ∈ Q), (1 : ℝ)/(p : ℝ) := (sum_filter ..).symm
      _ = ∑ p ∈ Q, (1 : ℝ)/(p : ℝ) := by rw [filter_mem_eq_inter, inter_eq_right.mpr hQP]
  simp_rw [sub_div]
  rw [sum_sub_distrib, hcard]

end TruncBrunResiduePf1221
