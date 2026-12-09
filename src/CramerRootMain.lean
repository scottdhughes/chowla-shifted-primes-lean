import CramerPlan

/-!
# Local root proof (NOT submitted): `Cramer.Main` from the plan statements `CramerPlan.RangeBound`,
`MobPlan.DyadicSum`, `CramerPlan.PrimePowers`, `CramerPlan.CzLog`, taken as hypotheses.
-/

namespace CramerRoot

open Finset

lemma atInt_norm_le {f : ℕ → ℂ} (hf : Mob.MultD f) (m : ℤ) : ‖Mob.atInt f m‖ ≤ 1 := by
  unfold Mob.atInt
  split_ifs
  · exact hf.2.2 _
  · simp

lemma cZ_pos (w : ℝ) : 0 < Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by
    have := (Finset.mem_filter.mp hp).2.two_le
    exact_mod_cast this
  apply div_pos <;> linarith

lemma RZ_nonneg (w : ℝ) (n : ℕ) : 0 ≤ ArcsMS.RZ w n := by
  unfold ArcsMS.RZ; split_ifs <;> norm_num

lemma RZ_le_one (w : ℝ) (n : ℕ) : ArcsMS.RZ w n ≤ 1 := by
  unfold ArcsMS.RZ; split_ifs <;> norm_num

lemma Lw_nonneg (w : ℝ) (n : ℕ) : 0 ≤ Cof2.Lw w n := by
  unfold Cof2.Lw; exact mul_nonneg (cZ_pos w).le (RZ_nonneg w n)

lemma Lw_le (w : ℝ) (n : ℕ) : Cof2.Lw w n ≤ Rough.cZ w := by
  unfold Cof2.Lw
  calc Rough.cZ w * ArcsMS.RZ w n ≤ Rough.cZ w * 1 :=
        mul_le_mul_of_nonneg_left (RZ_le_one w n) (cZ_pos w).le
    _ = Rough.cZ w := by ring

/-- For large `x`, `x^{1/2} L ≤ x L^{-1/2+η}` (`η > 0`). -/
lemma eventually_sqrt_log (η : ℝ) (hη : 0 < η) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 1 ≤ Real.log x ∧
      x ^ (1 / 2 : ℝ) * Real.log x ≤ x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ) (by norm_num : (0:ℝ) < 1 / 2)).bound
    (by norm_num : (0:ℝ) < 1)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp h
  refine ⟨max X1 (Real.exp 1), fun x hx => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  refine ⟨hL, ?_⟩
  have hb := hX1 x hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
    abs_of_nonneg (Real.rpow_nonneg hxpos.le _), one_mul] at hb
  -- L = L^{3/2} L^{-1/2}, x = x^{1/2} x^{1/2}
  have hLsplit : Real.log x = Real.log x ^ (3 / 2 : ℝ) * Real.log x ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hxsplit : x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hmono : Real.log x ^ (-(1 / 2 : ℝ)) ≤ Real.log x ^ (-(1 / 2 : ℝ) + η) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hs0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
  have hm0 : 0 ≤ Real.log x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hLpos.le _
  calc x ^ (1 / 2 : ℝ) * Real.log x
      = x ^ (1 / 2 : ℝ) * (Real.log x ^ (3 / 2 : ℝ) * Real.log x ^ (-(1 / 2 : ℝ))) := by
        rw [← hLsplit]
    _ ≤ x ^ (1 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-(1 / 2 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hs0
        exact mul_le_mul_of_nonneg_right hb hm0
    _ = x * Real.log x ^ (-(1 / 2 : ℝ)) := by rw [← mul_assoc, ← hxsplit]
    _ ≤ x * Real.log x ^ (-(1 / 2 : ℝ) + η) := mul_le_mul_of_nonneg_left hmono hxpos.le

/-- The root: `Cramer.Main` from the four plan statements. -/
theorem main_of (hR : CramerPlan.RangeBound) (hD : MobPlan.DyadicSum) (hP : CramerPlan.PrimePowers)
    (hC : CramerPlan.CzLog) : Cramer.Main := by
  intro hCof hV
  obtain ⟨B, hB⟩ := hR hCof hV
  obtain ⟨Cz, hCz⟩ := hC.2
  refine ⟨max B 1, ?_⟩
  intro η fa ν hη0 hη1 hfa hν
  obtain ⟨C, x0, hC0⟩ := hB η fa ν hη0 hη1 hfa hν
  obtain ⟨X1, hX1⟩ := eventually_sqrt_log η hη0
  set Cz' : ℝ := max Cz 0 with hCz'
  refine ⟨C + 3 + Cz', max (max x0 X1) (Real.exp 2), ?_⟩
  intro x hx f w hf hw1 hw2
  have hx0 : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX1 : X1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe2 : Real.exp 2 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe2
  obtain ⟨hL1, hsq⟩ := hX1 x hxX1
  have hL2 : 2 ≤ Real.log x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe2
  have hLpos : 0 < Real.log x := by linarith
  set L := Real.log x with hLdef
  -- w ≥ L ≥ 2, (log x)^B ≤ w, log w ≤ L^{1/2} ≤ L
  have hwL : L ≤ w := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (max B 1) := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
      _ ≤ w := hw1
  have hw2' : 2 ≤ w := le_trans hL2 hwL
  have hwB : L ^ B ≤ w :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)) hw1
  have hlogw : Real.log w ≤ L := by
    have h1 : Real.log w ≤ L ^ (1 / 2 : ℝ) := by
      calc Real.log w ≤ Real.log (Real.exp (L ^ (1 / 2 : ℝ))) :=
            Real.log_le_log (by linarith) hw2
        _ = L ^ (1 / 2 : ℝ) := Real.log_exp _
    have h2 : L ^ (1 / 2 : ℝ) ≤ L := by
      calc L ^ (1 / 2 : ℝ) ≤ L ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = L := Real.rpow_one L
    linarith
  have hcz : Rough.cZ w ≤ Cz' * L := by
    have h1 := hCz w hw2'
    have hlw0 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
    calc Rough.cZ w ≤ Cz * Real.log w := h1
      _ ≤ Cz' * Real.log w := mul_le_mul_of_nonneg_right (le_max_left _ _) hlw0
      _ ≤ Cz' * L := mul_le_mul_of_nonneg_left hlogw (le_max_right _ _)
  -- notation
  set g : ℕ → ℂ := fun n => Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) with hg
  have hg1 : ∀ n, ‖g n‖ ≤ 1 := fun n => atInt_norm_le hf _
  set t' : ℕ → ℂ := fun n =>
    (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) * g n with ht'
  set M : ℝ := L + Rough.cZ w with hM
  have hMpos : 0 < M := by have := cZ_pos w; linarith
  -- each term of t' is at most M for n ≤ ⌊x⌋
  have ht'le : ∀ n, n ≤ ⌊x⌋₊ → ‖t' n‖ ≤ M := by
    intro n hn
    simp only [ht', norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ L := by
      refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; simp only [Nat.cast_zero, Real.log_zero]; linarith
      · apply Real.log_le_log (by exact_mod_cast hpos)
        exact le_trans (by exact_mod_cast hn) (Nat.floor_le hxpos.le)
    have hLw0 := Lw_nonneg w n
    have hLw := Lw_le w n
    have habs : |ArithmeticFunction.vonMangoldt n - Cof2.Lw w n| ≤ M := by
      rw [abs_le]; constructor <;> linarith
    calc |ArithmeticFunction.vonMangoldt n - Cof2.Lw w n| * ‖g n‖ ≤ M * 1 :=
          mul_le_mul habs (hg1 n) (norm_nonneg _) hMpos.le
      _ = M := by ring
  -- the rescaled sequence for DyadicSum
  set t : ℕ → ℂ := fun n => if n ≤ ⌊x⌋₊ then ((M : ℂ))⁻¹ * t' n else 0 with ht
  have ht1 : ∀ n, ‖t n‖ ≤ 1 := by
    intro n
    simp only [ht]
    split_ifs with hn
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
      rw [inv_mul_le_iff₀ hMpos, mul_one]
      exact ht'le n hn
    · simp
  have hsum_t : ∀ s : Finset ℕ, (∀ n ∈ s, n ≤ ⌊x⌋₊) →
      ∑ n ∈ s, t n = ((M : ℂ))⁻¹ * ∑ n ∈ s, t' n := by
    intro s hs
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [ht, ite_eq_left_iff, if_pos (hs n hn)]
  have hrange : ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → 2 * y ≤ x →
      ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, t n‖ ≤ (C * L ^ (-(1 / 2 : ℝ) + η) / M) * y := by
    intro y hy1 hy2
    have hy0 : 0 ≤ y := le_trans (div_nonneg (Real.rpow_nonneg hxpos.le _) (by norm_num)) hy1
    have hyx : y ≤ x := by linarith
    have hs : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, n ≤ ⌊x⌋₊ := by
      intro n hn
      exact le_trans (Finset.mem_Ioc.mp hn).2 (Nat.floor_le_floor hy2)
    rw [hsum_t _ hs, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    have hb := hC0 x hx0 y hy1 hyx f w hf hwB hw2
    rw [inv_mul_le_iff₀ hMpos]
    calc ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, t' n‖ ≤ C * y * L ^ (-(1 / 2 : ℝ) + η) := hb
      _ = M * (C * L ^ (-(1 / 2 : ℝ) + η) / M * y) := by field_simp
  have hx1 : (1 : ℝ) ≤ x := by
    have : (1:ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2:ℝ); linarith
    linarith
  have hdy := hD t x (C * L ^ (-(1 / 2 : ℝ) + η) / M) hx1 ht1 hrange
  have hIcc : ∀ n ∈ Icc 1 ⌊x⌋₊, n ≤ ⌊x⌋₊ := fun n hn => (Finset.mem_Icc.mp hn).2
  rw [hsum_t _ hIcc, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos,
    inv_mul_le_iff₀ hMpos] at hdy
  -- ‖Σ t'‖ ≤ M x^{1/2} + C x L^e
  have hmain : ‖∑ n ∈ Icc 1 ⌊x⌋₊, t' n‖ ≤
      M * x ^ (1 / 2 : ℝ) + C * x * L ^ (-(1 / 2 : ℝ) + η) := by
    calc ‖∑ n ∈ Icc 1 ⌊x⌋₊, t' n‖ ≤ M * (x ^ (1 / 2 : ℝ) + C * L ^ (-(1 / 2 : ℝ) + η) / M * x) := hdy
      _ = M * x ^ (1 / 2 : ℝ) + C * x * L ^ (-(1 / 2 : ℝ) + η) := by field_simp
  -- prime powers
  have hpp : ‖∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖ ≤ 2 * x ^ (1 / 2 : ℝ) * L := by
    refine le_trans (norm_sum_le _ _) ?_
    have h1 : ∀ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖ ≤ ArithmeticFunction.vonMangoldt n := by
      intro n _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc ArithmeticFunction.vonMangoldt n * ‖g n‖ ≤ ArithmeticFunction.vonMangoldt n * 1 :=
            mul_le_mul_of_nonneg_left (hg1 n) ArithmeticFunction.vonMangoldt_nonneg
        _ = _ := by ring
    refine le_trans (Finset.sum_le_sum h1) ?_
    refine le_trans (hP ⌊x⌋₊) ?_
    have hfl0 : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hsq1 : (⌊x⌋₊ : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hfl0 hfl (by norm_num)
    have hlog1 : Real.log (⌊x⌋₊ : ℝ) ≤ L := by
      rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast hpos) hfl
    have hlog0 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_natCast_nonneg _
    have hs0 : 0 ≤ (⌊x⌋₊ : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hfl0 _
    have h2 : 2 * (⌊x⌋₊ : ℝ) ^ (1 / 2 : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) * L := by
      apply mul_le_mul _ hlog1 hlog0 (by positivity)
      linarith
    exact h2
  -- the prime sum is the Λ sum minus the prime powers
  have hsplit : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * g p =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n -
        ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime, add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hdiff : ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n -
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * g n = ∑ n ∈ Icc 1 ⌊x⌋₊, t' n := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [ht']
    push_cast
    ring
  -- assemble
  have hgoal : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * g p -
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * g n =
      ∑ n ∈ Icc 1 ⌊x⌋₊, t' n - ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n := by
    rw [hsplit, ← hdiff]; ring
  have hMle : M ≤ (1 + Cz') * L := by simp only [hM]; nlinarith [hcz]
  have hs0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
  have hCz'0 : 0 ≤ Cz' := le_max_right _ _
  have key : ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * g p -
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * g n‖ ≤ (C + 3 + Cz') * x * L ^ (-(1 / 2 : ℝ) + η) := by
    rw [hgoal]
    calc ‖∑ n ∈ Icc 1 ⌊x⌋₊, t' n - ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖
        ≤ ‖∑ n ∈ Icc 1 ⌊x⌋₊, t' n‖ + ‖∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖ := norm_sub_le _ _
      _ ≤ (M * x ^ (1 / 2 : ℝ) + C * x * L ^ (-(1 / 2 : ℝ) + η)) + 2 * x ^ (1 / 2 : ℝ) * L :=
          add_le_add hmain hpp
      _ ≤ ((1 + Cz') * L * x ^ (1 / 2 : ℝ) + C * x * L ^ (-(1 / 2 : ℝ) + η)) +
            2 * x ^ (1 / 2 : ℝ) * L := by
          gcongr
      _ = (3 + Cz') * (x ^ (1 / 2 : ℝ) * L) + C * x * L ^ (-(1 / 2 : ℝ) + η) := by ring
      _ ≤ (3 + Cz') * (x * L ^ (-(1 / 2 : ℝ) + η)) + C * x * L ^ (-(1 / 2 : ℝ) + η) := by
          gcongr
      _ = (C + 3 + Cz') * x * L ^ (-(1 / 2 : ℝ) + η) := by ring
  exact key

end CramerRoot
