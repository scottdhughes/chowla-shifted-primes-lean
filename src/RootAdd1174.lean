import ParPlan

/-! Local root for `Par.MainAdd`: assumes exactly `ParPlan.FourierInd`, `ParPlan.MultOfAdditive`
(in this order). -/

namespace Root1174

open Finset

/-- `‖exp(-(2π i t b / M))‖ = 1`. -/
theorem norm_exp_neg (t b M : ℝ) :
    ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (b : ℂ) / (M : ℂ)))‖ = 1 := by
  have : -(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (b : ℂ) / (M : ℂ)) =
      ((-(2 * Real.pi * t * b / M) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem mainAdd_of (hF : ParPlan.FourierInd) (hMA : ParPlan.MultOfAdditive) : Par.MainAdd := by
  intro B0 hC η ν hη hη2 hν
  obtain ⟨C, x0, hCx⟩ := hC η 1 ν hη hη2 le_rfl hν
  refine ⟨C, x0, fun x hx d u k w hu hw1 hw2 => ?_⟩
  -- the modulus
  set N0 : ℕ := ⌊x⌋₊ + ν.natAbs with hN0
  set M : ℕ := 1 + ∑ m ∈ range (N0 + 1), ∑ j : Fin d, (u m j - k j).natAbs with hM
  have hMpos : 0 < M := by omega
  have hMbound : ∀ m : ℕ, m ≤ N0 → ∀ j : Fin d, |u m j - k j| < (M : ℤ) := by
    intro m hm j
    have h1 : (u m j - k j).natAbs ≤ ∑ j' : Fin d, (u m j' - k j').natAbs :=
      Finset.single_le_sum (f := fun j' => (u m j' - k j').natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : ∑ j' : Fin d, (u m j' - k j').natAbs ≤
        ∑ m' ∈ range (N0 + 1), ∑ j' : Fin d, (u m' j' - k j').natAbs :=
      Finset.single_le_sum (f := fun m' => ∑ j' : Fin d, (u m' j' - k j').natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    have h3 : (u m j - k j).natAbs < M := by omega
    have : ((u m j - k j).natAbs : ℤ) < (M : ℤ) := by exact_mod_cast h3
    rwa [Int.natCast_natAbs] at this
  -- characters and constants
  let e : (Fin d → Fin M) → ℕ → ℂ := fun t n => ∏ j : Fin d,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t j : ℕ) : ℂ) * (u n j : ℂ) / (M : ℂ))
  let c : (Fin d → Fin M) → ℂ := fun t => ∏ j : Fin d,
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((t j : ℕ) : ℂ) * (k j : ℂ) / (M : ℂ)))
  have hmult : ∀ t, Mob.MultD (e t) := fun t => hMA d M u t hu
  have hc1 : ∀ t, ‖c t‖ = 1 := by
    intro t
    simp only [c, norm_prod]
    refine Finset.prod_eq_one (fun j _ => ?_)
    have := norm_exp_neg ((t j : ℕ) : ℝ) ((k j : ℤ) : ℝ) ((M : ℕ) : ℝ)
    push_cast at this ⊢
    exact this
  -- the indicator, at integers
  let ind : ℤ → ℂ := fun N => if 0 < N ∧ u N.toNat = k then 1 else 0
  have hind : ∀ N : ℤ, N ≤ (N0 : ℤ) →
      ind N = ((M : ℂ) ^ d)⁻¹ * ∑ t : Fin d → Fin M, c t * Mob.atInt (e t) N := by
    intro N hN
    by_cases hpos : 0 < N
    · have hle : N.toNat ≤ N0 := by omega
      have hF' := hF d M (u N.toNat) k (hMbound N.toNat hle)
      simp only [ind, hpos, true_and, Mob.atInt, ite_true]
      rw [hF']
    · simp only [ind, hpos, false_and, ite_false, Mob.atInt, mul_zero, Finset.sum_const_zero]
  -- the two sums, rewritten with `ind`
  have hA : ((∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ 0 < (p : ℤ) + ν ∧
        u ((p : ℤ) + ν).toNat = k), Real.log (p : ℝ) : ℝ) : ℂ) =
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * ind ((p : ℤ) + ν) := by
    rw [← Finset.filter_filter, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [ind]
    split_ifs <;> simp
  have hB : ((∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν ∧
        u ((n : ℤ) + ν).toNat = k), Cof2.Lw w n : ℝ) : ℂ) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * ind ((n : ℤ) + ν) := by
    rw [Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [ind]
    split_ifs <;> simp
  -- ranges of the arguments
  have hpN : ∀ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (p : ℤ) + ν ≤ (N0 : ℤ) := by
    intro p hp
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have h' : ν ≤ |ν| := le_abs_self ν
    have h'' : (p : ℤ) ≤ (⌊x⌋₊ : ℤ) := by exact_mod_cast this
    push_cast [hN0]; omega
  have hnN : ∀ n ∈ Icc 1 ⌊x⌋₊, (n : ℤ) + ν ≤ (N0 : ℤ) := by
    intro n hn
    have := (Finset.mem_Icc.mp hn).2
    have h' : ν ≤ |ν| := le_abs_self ν
    have h'' : (n : ℤ) ≤ (⌊x⌋₊ : ℤ) := by exact_mod_cast this
    push_cast [hN0]; omega
  -- the per-character differences
  let X : (Fin d → Fin M) → ℂ := fun t =>
    ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt (e t) ((p : ℤ) + ν) -
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt (e t) ((n : ℤ) + ν)
  have hXb : ∀ t, ‖X t‖ ≤ C * x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
    intro t
    have := hCx x hx (e t) w (hmult t) hw1 hw2
    simpa [X, Nat.cast_one, one_mul] using this
  -- the identity
  have hid : ((∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ 0 < (p : ℤ) + ν ∧
        u ((p : ℤ) + ν).toNat = k), Real.log (p : ℝ) -
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν ∧
        u ((n : ℤ) + ν).toNat = k), Cof2.Lw w n : ℝ) : ℂ) =
      ((M : ℂ) ^ d)⁻¹ * ∑ t : Fin d → Fin M, c t * X t := by
    have hA' : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * ind ((p : ℤ) + ν) =
        ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) *
          (((M : ℂ) ^ d)⁻¹ * ∑ t : Fin d → Fin M, c t * Mob.atInt (e t) ((p : ℤ) + ν)) :=
      Finset.sum_congr rfl (fun p hp => by rw [hind _ (hpN p hp)])
    have hB' : ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * ind ((n : ℤ) + ν) =
        ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) *
          (((M : ℂ) ^ d)⁻¹ * ∑ t : Fin d → Fin M, c t * Mob.atInt (e t) ((n : ℤ) + ν)) :=
      Finset.sum_congr rfl (fun n hn => by rw [hind _ (hnN n hn)])
    rw [Complex.ofReal_sub, hA, hB, hA', hB']
    simp only [X, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := (Icc 1 ⌊x⌋₊).filter Nat.Prime), Finset.sum_comm (s := Icc 1 ⌊x⌋₊)]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun p _ => ?_)); ring
    · refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun n _ => ?_)); ring
  -- the bound
  have hcard : (Finset.univ : Finset (Fin d → Fin M)).card = M ^ d := by
    simp [Finset.card_univ, Fintype.card_fin]
  have hMd : (0 : ℝ) < (M : ℝ) ^ d := by positivity
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hid, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((M : ℝ) ^ d)⁻¹ * ‖∑ t : Fin d → Fin M, c t * X t‖
      ≤ ((M : ℝ) ^ d)⁻¹ * ∑ t : Fin d → Fin M, ‖c t * X t‖ := by
        gcongr; exact norm_sum_le _ _
    _ = ((M : ℝ) ^ d)⁻¹ * ∑ t : Fin d → Fin M, ‖X t‖ := by
        congr 1; refine Finset.sum_congr rfl (fun t _ => ?_); rw [norm_mul, hc1, one_mul]
    _ ≤ ((M : ℝ) ^ d)⁻¹ * ∑ _t : Fin d → Fin M, C * x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
        gcongr with t; exact hXb t
    _ = C * x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; field_simp

end Root1174
