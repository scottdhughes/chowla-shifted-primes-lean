import ParPlan

namespace GateLog1179
theorem weight_identity (l t z : Complex) : z - (Inv.inv l) * (t*z) = (1-t/l)*z := by ring
theorem exponent_identity (e : Real) : (-(1/2:Real)+e)-1 = -(3/2:Real)+e := by ring

open Finset Filter
noncomputable def pi (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

noncomputable def unweighted (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, a p

noncomputable def weighted (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ) : ℂ) * a p

theorem removal_error {a : ℕ → ℂ} {x : ℝ} (hx : 2 ≤ x)
    (ha : ∀ p ∈ Nat.primesLE ⌊x⌋₊, ‖a p‖ ≤ 1) :
    ‖unweighted a x‖ ≤ ‖weighted a x‖ / Real.log x +
      (pi x - Chebyshev.theta x / Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  let s := Nat.primesLE ⌊x⌋₊
  have hp (p : ℕ) (h : p ∈ s) : 0 ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ Real.log x := by
    obtain ⟨hpx, hprime⟩ := Nat.mem_primesLE.1 h
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    exact ⟨Real.log_nonneg (by exact_mod_cast hprime.one_le),
      Real.log_le_log hp0 ((Nat.le_floor_iff hx0.le).1 hpx)⟩
  have he (p : ℕ) (h : p ∈ s) : 0 ≤ 1 - Real.log (p : ℝ) / Real.log x := by
    have := (div_le_one hL).2 (hp p h).2
    linarith
  have hid : unweighted a x - ((Real.log x)⁻¹ : ℂ) * weighted a x =
      ∑ p ∈ s, ((1 - Real.log (p : ℝ) / Real.log x : ℝ) : ℂ) * a p := by
    unfold unweighted weighted
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    push_cast
    exact weight_identity _ _ _
  have herr : ‖unweighted a x - ((Real.log x)⁻¹ : ℂ) * weighted a x‖ ≤
      pi x - Chebyshev.theta x / Real.log x := by
    rw [hid]
    calc
      ‖∑ p ∈ s, ((1 - Real.log (p : ℝ) / Real.log x : ℝ) : ℂ) * a p‖
          ≤ ∑ p ∈ s, ‖((1 - Real.log (p : ℝ) / Real.log x : ℝ) : ℂ) * a p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ s, (1 - Real.log (p : ℝ) / Real.log x) := by
        apply sum_le_sum
        intro p hp'
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (he p hp')]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha p hp') (he p hp')
      _ = pi x - Chebyshev.theta x / Real.log x := by
        rw [sum_sub_distrib, ← sum_div, Chebyshev.theta_eq_sum_primesLE]
        simp [s, pi, Nat.primesLE_card_eq_primeCounting]
  have hn : ‖((Real.log x)⁻¹ : ℂ) * weighted a x‖ = ‖weighted a x‖ / Real.log x := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    ring
  calc ‖unweighted a x‖ = ‖((Real.log x)⁻¹ : ℂ) * weighted a x +
      (unweighted a x - ((Real.log x)⁻¹ : ℂ) * weighted a x)‖ := by congr 1; ring
    _ ≤ ‖((Real.log x)⁻¹ : ℂ) * weighted a x‖ +
      ‖unweighted a x - ((Real.log x)⁻¹ : ℂ) * weighted a x‖ := norm_add_le _ _
    _ ≤ ‖weighted a x‖ / Real.log x + (pi x - Chebyshev.theta x / Real.log x) := by
      rw [hn]
      exact add_le_add le_rfl herr

theorem removal_error_eventually : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ x : ℝ in atTop,
    ∀ a : ℕ → ℂ, (∀ p ∈ Nat.primesLE ⌊x⌋₊, ‖a p‖ ≤ 1) →
      ‖unweighted a x‖ ≤ ‖weighted a x‖ / Real.log x + D * x / Real.log x ^ (2 : ℕ) := by
  obtain ⟨K, hK⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  filter_upwards [hK, eventually_ge_atTop (2 : ℝ)] with x hK hx a ha
  have hx0 : 0 ≤ x := by linarith
  have hn : 0 ≤ x / Real.log x ^ (2 : ℕ) := by positivity
  have hb : pi x - Chebyshev.theta x / Real.log x ≤ max K 0 * x / Real.log x ^ (2 : ℕ) := by
    calc
      pi x - Chebyshev.theta x / Real.log x ≤ ‖pi x - Chebyshev.theta x / Real.log x‖ := Real.le_norm_self _
      _ ≤ K * (x / Real.log x ^ (2 : ℕ)) := by simpa only [pi, Real.norm_eq_abs, abs_of_nonneg hn] using hK
      _ ≤ max K 0 * x / Real.log x ^ (2 : ℕ) := by rw [mul_div_assoc]; gcongr; exact le_max_left _ _
  exact (removal_error hx ha).trans (add_le_add le_rfl hb)

/-- A single weighted estimate suffices; eta may even equal -1/2. -/
theorem logRemoval_single {a : ℕ → ℂ} {η C x0 : ℝ}
    (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1) (hη : -(1 / 2 : ℝ) ≤ η)
    (hW : ∀ x : ℝ, x0 ≤ x →
      ‖weighted a x‖ ≤ C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)) :
    ∃ C' x0' : ℝ, ∀ x : ℝ, x0' ≤ x →
      ‖unweighted a x‖ ≤ C' * x * Real.log x ^ (-(3 / 2 : ℝ) + η) := by
  obtain ⟨D, hD0, hD⟩ := removal_error_eventually
  have h : ∀ᶠ x : ℝ in atTop,
      ‖unweighted a x‖ ≤ (C + D) * x * Real.log x ^ (-(3 / 2 : ℝ) + η) := by
    filter_upwards [hD, eventually_ge_atTop x0, eventually_ge_atTop (Real.exp 1)] with x hd hx0 hxE
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxE
    have hL1 : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxE
    have hL : 0 < Real.log x := by linarith
    have herr := hd a (fun p hp => ha p (Nat.mem_primesLE.1 hp).2)
    have hpow : Real.log x ^ (-(1 / 2 : ℝ) + η) / Real.log x =
        Real.log x ^ (-(3 / 2 : ℝ) + η) := by
      calc
        _ = Real.log x ^ (-(1 / 2 : ℝ) + η) / Real.log x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hL, exponent_identity]
    have htwo : 1 / Real.log x ^ (2 : ℕ) = Real.log x ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hL.le, Real.rpow_two, one_div]
    have hpowle : Real.log x ^ (-2 : ℝ) ≤ Real.log x ^ (-(3 / 2 : ℝ) + η) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc
      ‖unweighted a x‖ ≤ ‖weighted a x‖ / Real.log x + D * x / Real.log x ^ (2 : ℕ) := herr
      _ ≤ (C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)) / Real.log x +
            D * x / Real.log x ^ (2 : ℕ) := by gcongr; exact hW x hx0
      _ = C * x * Real.log x ^ (-(3 / 2 : ℝ) + η) + D * x * Real.log x ^ (-2 : ℝ) := by
        rw [mul_div_assoc, hpow]
        congr 1
        rw [div_eq_mul_one_div, htwo]
      _ ≤ C * x * Real.log x ^ (-(3 / 2 : ℝ) + η) +
            D * x * Real.log x ^ (-(3 / 2 : ℝ) + η) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpowle (mul_nonneg hD0 hxpos.le))
      _ = (C + D) * x * Real.log x ^ (-(3 / 2 : ℝ) + η) := by ring
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  exact ⟨C + D, X, hX⟩


/-- Only positive shifted prime values need the norm bound; the shift may be zero. -/
theorem logRemoval_shifted {h : ℕ → ℂ} {ν : ℤ} {η C x0 : ℝ}
    (hh : ∀ p : ℕ, p.Prime → 0 < (p : ℤ) + ν → ‖h ((p : ℤ) + ν).toNat‖ ≤ 1)
    (hη : -(1 / 2 : ℝ) ≤ η)
    (hW : ∀ x : ℝ, x0 ≤ x →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * Mob.atInt h ((p : ℤ) + ν)‖ ≤
          C * x * Real.log x ^ (-(1 / 2 : ℝ) + η)) :
    ∃ C' x0' : ℝ, ∀ x : ℝ, x0' ≤ x →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Mob.atInt h ((p : ℤ) + ν)‖ ≤
        C' * x * Real.log x ^ (-(3 / 2 : ℝ) + η) := by
  have ha : ∀ p : ℕ, p.Prime → ‖Mob.atInt h ((p : ℤ) + ν)‖ ≤ 1 := by
    intro p hp
    unfold Mob.atInt
    split_ifs with hm
    · exact hh p hp hm
    · norm_num
  have hw : ∀ x : ℝ, x0 ≤ x →
      ‖weighted (fun p => Mob.atInt h ((p : ℤ) + ν)) x‖ ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
    simpa only [weighted, Nat.primesLE_eq_filter_Icc_one] using hW
  simpa only [unweighted, Nat.primesLE_eq_filter_Icc_one] using logRemoval_single ha hη hw

theorem LogRemoval : ParPlan.LogRemoval := by
  intro h ν η C x0 hh hη hW
  exact logRemoval_shifted (fun p _ _ => hh _) (by linarith) hW


theorem main : ParPlan.LogRemoval := LogRemoval

end GateLog1179
