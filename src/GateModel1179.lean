import ParPlan
import ParPins

namespace GateModel1179
theorem model_factor (k b e p c x q : Real) : (k*b*(p/e))*(c*x*q) = (k*b/e*c)*x*(p*q) := by ring
theorem model_exponent (e d : Real) : (e-d)+(-(1/2:Real)+d) = -(1/2:Real)+e := by ring
open Finset

/-- The model is a scalar times the rough-indicator correlation; n=0 is excluded. -/
theorem model_sum_factor (h : ℕ → ℂ) (w x : ℝ) (ν : ℤ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (Cof2.Lw w n : ℂ) * Mob.atInt h ((n : ℤ) + ν)) =
      (Rough.cZ w : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊,
        Mob.atInt h ((n : ℤ) + ν) * Mob.atInt (fun m => (ArcsMS.RZ w m : ℂ)) (n : ℤ) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (mem_Icc.1 hn).1
  simp only [Mob.atInt, ite_eq_left hn0, Int.toNat_natCast, Cof2.Lw, Complex.ofReal_mul]
  ring

/-- General form: one constant works for every multiplicative h equal to -1 on primes. -/
theorem model_uniform (hCZ : ParPlan.CZLog) (hR : ParPins.RZPin) (hC : ParPins.CZPin)
    (hMob : Mob.MobBody) (B η : ℝ) (ν : ℤ) (hB : 1 ≤ B) (hη : 0 < η) (hν : ν ≠ 0) :
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ h : ℕ → ℂ,
      Mob.MultD h → (∀ p : ℕ, p.Prime → h p = -1) →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (Cof2.Lw (Real.log x ^ B) n : ℂ) * Mob.atInt h ((n : ℤ) + ν)‖ ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
  let δ := min (η / 2) (1 / 4 : ℝ)
  have hd0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hdhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hdη : δ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have he : 0 < η - δ := sub_pos.2 hdη
  obtain ⟨K, hK⟩ := hCZ
  let K' := max K 0
  have hK0 : 0 ≤ K' := le_max_right _ _
  obtain ⟨D, X, hD⟩ := hMob δ 1 1 ν 0 hd0 hdhalf (by norm_num) (by norm_num)
    (by simpa using Ne.symm hν)
  let D' := max D 0
  have hD0 : 0 ≤ D' := le_max_right _ _
  refine ⟨K' * B / (η - δ) * D', max X (Real.exp 2), ?_⟩
  intro x hx h hh hp
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hxE : Real.exp 2 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hxE
  have hL2 : 2 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hxE
  have hL0 : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hw : 2 ≤ Real.log x ^ B := hL2.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 hB)
  have hB0 : 0 ≤ B := by linarith
  have hc0 : 0 ≤ Rough.cZ (Real.log x ^ B) := (by norm_num : (0 : ℝ) ≤ 1).trans (hC _)
  have hc : Rough.cZ (Real.log x ^ B) ≤ K' * B * (Real.log x ^ (η - δ) / (η - δ)) := by
    calc
      _ ≤ K * Real.log (Real.log x ^ B) := hK _ hw
      _ ≤ K' * Real.log (Real.log x ^ B) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg (by linarith))
      _ = K' * B * Real.log (Real.log x) := by rw [Real.log_rpow hL0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hL0.le he) (mul_nonneg hK0 hB0)
  have hcorr := hD x hxX (fun n => (ArcsMS.RZ (Real.log x ^ B) n : ℂ)) h
    (hR _) hh (fun p hprime _ => hp p hprime)
  simp only [Nat.cast_one, one_mul, add_zero] at hcorr
  have hcorr' : ‖∑ n ∈ Icc 1 ⌊x⌋₊,
      Mob.atInt h ((n : ℤ) + ν) * Mob.atInt (fun n => (ArcsMS.RZ (Real.log x ^ B) n : ℂ)) (n : ℤ)‖ ≤
      D' * x * Real.log x ^ (-(1 / 2 : ℝ) + δ) := by
    apply hcorr.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left D 0) hx0)
      (Real.rpow_nonneg hL0.le _)
  rw [model_sum_factor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
  calc
    _ ≤ (K' * B * (Real.log x ^ (η - δ) / (η - δ))) *
        (D' * x * Real.log x ^ (-(1 / 2 : ℝ) + δ)) :=
      mul_le_mul hc hcorr' (norm_nonneg _) (by positivity)
    _ = (K' * B / (η - δ) * D') * x *
        (Real.log x ^ (η - δ) * Real.log x ^ (-(1 / 2 : ℝ) + δ)) := model_factor _ _ _ _ _ _ _
    _ = _ := by rw [← Real.rpow_add hL0, model_exponent]

theorem modelBound_of (hCZ : ParPlan.CZLog) (hML : ParPins.MuLamPin)
    (hR : ParPins.RZPin) (hC : ParPins.CZPin) : ParPlan.ModelBound := by
  intro hMob B η ν hB hη hν
  obtain ⟨C, X, h⟩ := model_uniform hCZ hR hC hMob B η ν hB hη hν
  exact ⟨C, X, fun x hx => ⟨h x hx Par.mu hML.1 (fun p hp => (hML.2.2 p hp).1),
    h x hx Par.lam hML.2.1 (fun p hp => (hML.2.2 p hp).2)⟩⟩

theorem main (hCZ : ParPlan.CZLog) (hML : ParPins.MuLamPin)
    (hR : ParPins.RZPin) (hC : ParPins.CZPin) : ParPlan.ModelBound :=
  modelBound_of hCZ hML hR hC

end GateModel1179
