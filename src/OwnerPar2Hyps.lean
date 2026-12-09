import Par2Defs
import AuditNoShiuFinal

/-!
Audit discharge of `Par2.MuRoughIn` (Parity2): the first sentence of Corollary cor:parity UNIFORMLY in the
function, from Theorems thm:mobius (`Mob.MobBody`) and thm:cramer (`Cramer.CramerBody`) of the chain, and its instance
at `μ` restricted to the integers free of prime factors `≤ Z`.
-/

namespace OwnerPar2Hyps

open Finset Filter

theorem model_uniform_cutoff (hCZ : ParPlan.CZLog) (hR : ParPins.RZPin) (hC : ParPins.CZPin)
    (hMob : Mob.MobBody) (B η : ℝ) (ν : ℤ) (hB : 1 ≤ B) (hη : 0 < η) (hν : ν ≠ 0) :
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ h : ℕ → ℂ,
      Mob.MultD h → (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 / 2 : ℝ)) < (p : ℝ) → h p = -1) →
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
  have hcutoff : Real.exp (Real.log x ^ (1 / 2 : ℝ)) ≤
      Real.exp (Real.log x ^ (1 - δ)) := by
    apply Real.exp_le_exp.mpr
    apply Real.rpow_le_rpow_of_exponent_le hL1
    linarith
  have hcorr := hD x hxX (fun n => (ArcsMS.RZ (Real.log x ^ B) n : ℂ)) h
    (hR _) hh (fun p hprime hlarge => hp p hprime (hcutoff.trans_lt hlarge))
  simp only [Nat.cast_one, one_mul, add_zero] at hcorr
  have hcorr' : ‖∑ n ∈ Icc 1 ⌊x⌋₊,
      Mob.atInt h ((n : ℤ) + ν) * Mob.atInt (fun n => (ArcsMS.RZ (Real.log x ^ B) n : ℂ)) (n : ℤ)‖ ≤
      D' * x * Real.log x ^ (-(1 / 2 : ℝ) + δ) := by
    apply hcorr.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left D 0) hx0)
      (Real.rpow_nonneg hL0.le _)
  rw [GateModel1179.model_sum_factor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
  calc
    _ ≤ (K' * B * (Real.log x ^ (η - δ) / (η - δ))) *
        (D' * x * Real.log x ^ (-(1 / 2 : ℝ) + δ)) :=
      mul_le_mul hc hcorr' (norm_nonneg _) (by positivity)
    _ = (K' * B / (η - δ) * D') * x *
        (Real.log x ^ (η - δ) * Real.log x ^ (-(1 / 2 : ℝ) + δ)) := GateModel1179.model_factor _ _ _ _ _ _ _
    _ = _ := by rw [← Real.rpow_add hL0, GateModel1179.model_exponent]

/-- thm:mobius and thm:cramer give `∑_{p ≤ x} h(p + ν) ≪ x L^{-3/2+η}` with ONE constant for every multiplicative `h`
with values in the unit disc and `h(p) = -1` at the primes `p > exp(L^{1/2})`. -/
theorem upar (hCr : Cramer.CramerBody) (hMob : Mob.MobBody) :
    ∀ (η : ℝ) (ν : ℤ), 0 < η → ν ≠ 0 → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ h : ℕ → ℂ, Mob.MultD h →
      (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 / 2 : ℝ)) < (p : ℝ) → h p = -1) →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Mob.atInt h ((p : ℤ) + ν)‖ ≤
        C * x * Real.log x ^ (-(3 / 2 : ℝ) + η) := by
  intro η ν hη hν
  let ε := min η (1 / 4 : ℝ)
  have he0 : 0 < ε := lt_min hη (by norm_num)
  have hehalf : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have heη : ε ≤ η := min_le_left _ _
  obtain ⟨B0, hB0⟩ := AuditPA.n38.mp hCr
  obtain ⟨C1, X1, hC1⟩ := hB0 ε 1 ν he0 hehalf (by norm_num) hν
  obtain ⟨C2, X2, hC2⟩ := model_uniform_cutoff AuditPA.n50 AuditPA.n49 AuditPA.n64
    hMob (max B0 1) ε ν (le_max_right _ _) he0 hν
  obtain ⟨D, hD0, hD⟩ := GateLog1179.removal_error_eventually
  let C := max (C1 + C2) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hfinal : ∀ᶠ x : ℝ in atTop, ∀ h : ℕ → ℂ, Mob.MultD h →
      (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 / 2 : ℝ)) < (p : ℝ) → h p = -1) →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Mob.atInt h ((p : ℤ) + ν)‖ ≤
        (C + D) * x * Real.log x ^ (-(3 / 2 : ℝ) + η) := by
    filter_upwards [GateCramer1179.cramer_range B0, hD,
      eventually_ge_atTop X1, eventually_ge_atTop X2,
      eventually_ge_atTop (Real.exp 2)] with x hr hd hx1 hx2 hxE
    intro h hh hp
    have hxpos : 0 < x := (Real.exp_pos 2).trans_le hxE
    have hL2 : 2 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hxE
    have hL1 : 1 ≤ Real.log x := by linarith
    have hL : 0 < Real.log x := by linarith
    have hc := hC1 x hx1 h (Real.log x ^ max B0 1) hh hr.1 hr.2
    simp only [Nat.cast_one, one_mul] at hc
    have hm := hC2 x hx2 h hh hp
    have hw : ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * Mob.atInt h ((p : ℤ) + ν)‖ ≤
          C * x * Real.log x ^ (-(1 / 2 : ℝ) + ε) := by
      calc
        _ ≤ ‖(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
              (Real.log (p : ℝ) : ℂ) * Mob.atInt h ((p : ℤ) + ν)) -
            ∑ n ∈ Icc 1 ⌊x⌋₊, (Cof2.Lw (Real.log x ^ max B0 1) n : ℂ) *
              Mob.atInt h ((n : ℤ) + ν)‖ +
            ‖∑ n ∈ Icc 1 ⌊x⌋₊, (Cof2.Lw (Real.log x ^ max B0 1) n : ℂ) *
              Mob.atInt h ((n : ℤ) + ν)‖ := norm_le_norm_sub_add _ _
        _ ≤ C1 * x * Real.log x ^ (-(1 / 2 : ℝ) + ε) +
            C2 * x * Real.log x ^ (-(1 / 2 : ℝ) + ε) := add_le_add hc hm
        _ = (C1 + C2) * x * Real.log x ^ (-(1 / 2 : ℝ) + ε) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hxpos.le)
          (Real.rpow_nonneg hL.le _)
    have ha : ∀ p ∈ Nat.primesLE ⌊x⌋₊, ‖Mob.atInt h ((p : ℤ) + ν)‖ ≤ 1 := by
      intro p _
      unfold Mob.atInt
      split_ifs
      · exact hh.2.2 _
      · norm_num
    have herr := hd (fun p => Mob.atInt h ((p : ℤ) + ν)) ha
    simp only [GateLog1179.unweighted, GateLog1179.weighted,
      Nat.primesLE_eq_filter_Icc_one] at herr
    have hpow : Real.log x ^ (-(1 / 2 : ℝ) + ε) / Real.log x =
        Real.log x ^ (-(3 / 2 : ℝ) + ε) := by
      calc
        _ = Real.log x ^ (-(1 / 2 : ℝ) + ε) / Real.log x ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hL, GateLog1179.exponent_identity]
    have htwo : 1 / Real.log x ^ (2 : ℕ) = Real.log x ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hL.le, Real.rpow_two, one_div]
    have hpowle : Real.log x ^ (-2 : ℝ) ≤ Real.log x ^ (-(3 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc
      _ ≤ (C * x * Real.log x ^ (-(1 / 2 : ℝ) + ε)) / Real.log x +
          D * x / Real.log x ^ (2 : ℕ) :=
        herr.trans (add_le_add (div_le_div_of_nonneg_right hw hL.le) le_rfl)
      _ = C * x * Real.log x ^ (-(3 / 2 : ℝ) + ε) +
          D * x * Real.log x ^ (-2 : ℝ) := by
        rw [mul_div_assoc, hpow]
        congr 1
        rw [div_eq_mul_one_div, htwo]
      _ ≤ C * x * Real.log x ^ (-(3 / 2 : ℝ) + ε) +
          D * x * Real.log x ^ (-(3 / 2 : ℝ) + ε) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpowle (mul_nonneg hD0 hxpos.le))
      _ = (C + D) * x * Real.log x ^ (-(3 / 2 : ℝ) + ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
        (mul_nonneg (add_nonneg hC0 hD0) hxpos.le)
  obtain ⟨X, hX⟩ := eventually_atTop.1 hfinal
  exact ⟨C + D, X, hX⟩

/-- The complex cast of `Par2.muRough Z` is multiplicative with values in the unit disc, for every real `Z`. -/
theorem muRough_multD (Z : ℝ) : Mob.MultD (fun n : ℕ => ((Par2.muRough Z n : ℝ) : ℂ)) := by
  have heq (n : ℕ) : ((Par2.muRough Z n : ℝ) : ℂ) =
      Par.mu n * (ArcsMS.RZ Z n : ℂ) := by
    classical
    unfold Par2.muRough
    split_ifs with hn
    · have hr : ArcsMS.RZ Z n = 1 := ite_eq_left hn
      rw [hr]
      simp [Par.mu]
    · have hr : ArcsMS.RZ Z n = 0 := ite_eq_right hn
      rw [hr]
      simp
  have hm := AuditPA.n47.1
  have hr := AuditPA.n49 Z
  refine ⟨?_, ?_, ?_⟩
  · change ((Par2.muRough Z 1 : ℝ) : ℂ) = 1
    rw [heq, hm.1, one_mul]
    exact hr.1
  · intro m n hmn
    simp only [heq, hm.2.1 m n hmn, hr.2.1 m n hmn]
    ring
  · intro n
    change ‖((Par2.muRough Z n : ℝ) : ℂ)‖ ≤ 1
    rw [heq, norm_mul]
    exact (mul_le_mul (hm.2.2 n) (hr.2.2 n) (norm_nonneg _) (by norm_num)).trans_eq
      (one_mul 1)

/-- `Par2.muRough Z p = -1` at a prime `p > Z`. -/
theorem muRough_prime (Z : ℝ) (p : ℕ) (hp : p.Prime) (hZ : Z < (p : ℝ)) : Par2.muRough Z p = -1 := by
  have hr : Par2.Rough Z p := by
    simpa only [Par2.Rough, Nat.Prime.primeFactors hp, Finset.mem_singleton,
      forall_eq] using hZ
  simp [Par2.muRough, hr, ArithmeticFunction.moebius_apply_prime hp]

/-- `Par2.atInt` is `Mob.atInt` after the cast. -/
theorem atInt_cast (f : ℕ → ℝ) (m : ℤ) :
    ((Par2.atInt f m : ℝ) : ℂ) = Mob.atInt (fun n : ℕ => ((f n : ℝ) : ℂ)) m := by
  unfold Par2.atInt Mob.atInt
  split_ifs <;> rfl

/-- The hypothesis `Par2.MuRoughIn` of Parity2, from the two theorems of the chain. -/
theorem muRoughIn_of (hCr : Cramer.CramerBody) (hMob : Mob.MobBody) : Par2.MuRoughIn := by
  intro η ν hη hν
  obtain ⟨C, X, h⟩ := upar hCr hMob η ν hη hν
  refine ⟨C, X, ?_⟩
  intro x hx Z hZ
  have hb := h x hx (fun n => ((Par2.muRough Z n : ℝ) : ℂ)) (muRough_multD Z)
    (fun p hp hlarge => by
      rw [muRough_prime Z p hp (hZ.trans_lt hlarge)]
      simp)
  simpa only [← atInt_cast, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs] using hb

/-- The same from the four literature inputs of the chain (the route without Shiu's theorem). -/
theorem muRoughIn (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Par2.MuRoughIn :=
  muRoughIn_of (AuditCramerFinal.cramerBody hF hk hf hs) (AuditNoShiuFinal.mobBody hF hk hf hs)

end OwnerPar2Hyps
