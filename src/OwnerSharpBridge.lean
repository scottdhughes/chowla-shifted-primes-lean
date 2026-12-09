import SharpDefs
import MobDefs
import CramerDefs

/-!
Audit bridge for Sharp: the two conclusions of `SharpDefs` in the expressions of the chain's Theorem
thm:mobius (`Mob.MobBody`) and Theorem thm:cramer (`Cramer.CramerBody`), and what they say about those theorems.
-/

namespace OwnerSharpBridge

open Finset

/-- `μ` as a function `ℕ → ℂ`. -/
noncomputable def muC : ℕ → ℂ := fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)

/-- The sum of `Mob.MobBody` at `g = μ`, `a1 = a2 = 1`, `b1 = 0`, `b2 = ν` (copied from `MobDefs`). -/
noncomputable def mobExpr (f : ℕ → ℂ) (ν : ℤ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, Mob.atInt muC (((1 : ℕ) : ℤ) * (n : ℤ) + 0) * Mob.atInt f (((1 : ℕ) : ℤ) * (n : ℤ) + ν)

/-- The difference inside the norm of `Cramer.CramerBody` at `fa = 1` (copied from `CramerDefs`). -/
noncomputable def cramExpr (f : ℕ → ℂ) (w : ℝ) (ν : ℤ) (x : ℝ) : ℂ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt f (((1 : ℕ) : ℤ) * (p : ℤ) + ν) -
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt f (((1 : ℕ) : ℤ) * (n : ℤ) + ν)

theorem atInt_eq (f : ℕ → ℂ) (m : ℤ) : Sharp.atInt f m = Mob.atInt f m := by
  rfl

theorem multD_of_signMult {f : ℕ → ℂ} (h : Sharp.SignMult f) : Mob.MultD f := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro n
  rcases h.2.2 n with hn | hn <;> simp [hn]

theorem muC_multD : Mob.MultD muC := by
  refine ⟨?_, ?_, ?_⟩
  · simp [muC]
  · intro m n hmn
    simp only [muC,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul]
  · intro n
    rcases ArithmeticFunction.moebius_eq_or n with hn | hn | hn <;> simp [muC, hn]

theorem muC_prime (p : ℕ) (hp : p.Prime) : muC p = -1 := by
  simp [muC, ArithmeticFunction.moebius_apply_prime hp]

theorem mobSum_eq (f : ℕ → ℂ) (ν : ℤ) (x : ℝ) : Sharp.mobSum f ν x = mobExpr f ν x := by
  unfold Sharp.mobSum mobExpr
  apply Finset.sum_congr rfl
  intro n hn
  have hnpos : (0 : ℤ) < n := by
    exact_mod_cast (Finset.mem_Icc.mp hn).1
  simp only [Nat.cast_one, one_mul, add_zero, Sharp.atInt, Mob.atInt,
    ite_eq_left hnpos, Int.toNat_natCast, muC]

theorem cramDiff_eq (f : ℕ → ℂ) (w : ℝ) (ν : ℤ) (x : ℝ) : Sharp.cramDiff f w ν x = cramExpr f w ν x := by
  have hLw : ∀ (v : ℝ) (n : ℕ), Cof2.Lw v n = Moduli.Lw v n := fun _ _ => rfl
  simp only [Sharp.cramDiff, cramExpr, Nat.cast_one, one_mul, atInt_eq, hLw]

/-- The first sentence of prop:sharp in the expression of Theorem thm:mobius. -/
theorem body1_chain (h : Sharp.Body1) :
    ∀ ν : ℤ, ν ≠ 0 → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∃ f : ℕ → ℂ, Mob.MultD f ∧
      (∀ n : ℕ, f n = 1 ∨ f n = -1) ∧ c * x / Real.log x ≤ (mobExpr f ν x).re := by
  intro ν hν
  obtain ⟨c, x0, hc, hx0⟩ := h ν hν
  refine ⟨c, x0, hc, ?_⟩
  intro x hx
  obtain ⟨f, hf, hbound⟩ := hx0 x hx
  exact ⟨f, multD_of_signMult hf, hf.2.2, (mobSum_eq f ν x) ▸ hbound⟩

/-- The second sentence of prop:sharp as printed: for `w` in the range of Theorem thm:cramer, whatever `B0` is,
in the expression of that theorem. -/
theorem body2_chain (h : Sharp.Body2) (B0 : ℝ) :
    ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ,
      Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) → ∃ f : ℕ → ℂ, Mob.MultD f ∧
        (∀ n : ℕ, f n = 1 ∨ f n = -1) ∧ c * x / Real.log x ≤ ‖cramExpr f w ν x‖ := by
  intro ν hν hev
  obtain ⟨c, x0, hc, hx0⟩ := h ν hν hev
  refine ⟨c, x0, hc, ?_⟩
  intro x hx w _ hw
  obtain ⟨f, hf, hbound⟩ := hx0 x hx w hw
  exact ⟨f, multD_of_signMult hf, hf.2.2, (cramDiff_eq f w ν x) ▸ hbound⟩

/-- Theorem thm:mobius cannot hold with `o(x / log x)` in place of its bound, even for `g = μ`. -/
theorem mob_sharp (h : Sharp.Body1) (ν : ℤ) (hν : ν ≠ 0) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ f : ℕ → ℂ, Mob.MultD f →
        ‖mobExpr f ν x‖ ≤ ε * x / Real.log x := by
  intro hsmall
  obtain ⟨c, x1, hc, hlarge⟩ := body1_chain h ν hν
  obtain ⟨x2, hsmall⟩ := hsmall (c / 2) (by positivity)
  let x := max (max x1 x2) 2
  have hx1 : x1 ≤ x := (le_max_left x1 x2).trans (le_max_left _ _)
  have hx2 : x2 ≤ x := (le_max_right x1 x2).trans (le_max_left _ _)
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  have hlog : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  obtain ⟨f, hf, _, hbound⟩ := hlarge x hx1
  have hle := hbound.trans ((Complex.re_le_norm _).trans (hsmall x hx2 f hf))
  have hgap : (c / 2) * x / Real.log x < c * x / Real.log x :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hx) hlog
  exact (not_lt_of_ge hle) hgap

private lemma eventually_cramer_range (B0 : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x ^ B0 ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) := by
  have hsmall :=
    ((isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).const_mul_left B0).bound
      (c := 1) zero_lt_one
  have hevent := Real.tendsto_log_atTop.eventually hsmall
  filter_upwards [hevent, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hlog := Real.log_pos hx1
  rw [Real.rpow_def_of_pos hlog]
  apply Real.exp_le_exp.mpr
  have hbound : |B0 * Real.log (Real.log x)| ≤ Real.log x ^ (1 / 2 : ℝ) := by
    simpa only [Real.norm_eq_abs, one_mul, abs_of_pos (Real.rpow_pos_of_pos hlog _)] using hx
  exact (le_abs_self _).trans (by simpa only [mul_comm] using hbound)

/-- Theorem thm:cramer cannot hold with `o(x / log x)` in place of its bound, whatever `B0` is. -/
theorem cram_sharp (h : Sharp.Body2) (B0 : ℝ) (ν : ℤ) (hν : ν ≠ 0) (hev : Even ν) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (f : ℕ → ℂ) (w : ℝ), Mob.MultD f →
        Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖cramExpr f w ν x‖ ≤ ε * x / Real.log x := by
  intro hsmall
  obtain ⟨c, x1, hc, hlarge⟩ := body2_chain h B0 ν hν hev
  obtain ⟨x2, hsmall⟩ := hsmall (c / 2) (by positivity)
  obtain ⟨x3, hrange⟩ := Filter.eventually_atTop.mp (eventually_cramer_range B0)
  let x := max (max x1 x2) (max x3 2)
  have hx1 : x1 ≤ x := (le_max_left x1 x2).trans (le_max_left _ _)
  have hx2 : x2 ≤ x := (le_max_right x1 x2).trans (le_max_left _ _)
  have hx3 : x3 ≤ x := (le_max_left x3 2).trans (le_max_right _ _)
  have hxge : (2 : ℝ) ≤ x := (le_max_right x3 2).trans (le_max_right _ _)
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hxge
  have hlog : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hxge)
  let w := Real.exp (Real.log x ^ (1 / 2 : ℝ))
  have hw : Real.log x ^ B0 ≤ w := hrange x hx3
  obtain ⟨f, hf, _, hbound⟩ := hlarge x hx1 w hw le_rfl
  have hle := hbound.trans (hsmall x hx2 f w hf hw le_rfl)
  have hgap : (c / 2) * x / Real.log x < c * x / Real.log x :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hx) hlog
  exact (not_lt_of_ge hle) hgap

end OwnerSharpBridge
