import TitchCorDefs

/-! Audit check of the draft `TitchCorDefs`: the corollary follows from Theorem thm:divisor (form of thm:cramer)
and Lemma lem:dkmodel as stated there (`Titch.MainTitch`). Lines 373-375 of the paper. -/

namespace OwnerTitchCor

open Finset Titch Filter Topology

theorem tauPin : Titch.TauPin := fun _ _ => rfl

theorem dk_multC (k : ℕ) : Weighted.MultC (dk k) := by
  refine ⟨?_, fun m n h => ?_⟩
  · show (((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) 1 : ℕ) : ℂ) = 1
    rw [(ArithmeticFunction.isMultiplicative_zeta.pow (k := k)).map_one]; norm_num
  · show (((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) (m * n) : ℕ) : ℂ) = dk k m * dk k n
    rw [(ArithmeticFunction.isMultiplicative_zeta.pow (k := k)).map_mul_of_coprime h]
    simp [dk]

theorem dk_norm (k n : ℕ) : ‖dk k n‖ = (TypeI.tau k n : ℝ) := by
  show ‖(((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) n : ℕ) : ℂ)‖ = _
  rw [Complex.norm_natCast]; rfl

/-- For every `c > 0` and `r > 0`, eventually `log L ≤ c L^r`. -/
theorem log_le_eventually (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ c * L ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound hc
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL h1
  have h2 : 0 ≤ Real.log L := Real.log_nonneg h1
  have h3 : 0 ≤ L ^ r := Real.rpow_nonneg (by linarith) r
  rwa [Real.norm_of_nonneg h2, Real.norm_of_nonneg h3] at hL

/-- The bookkeeping at one `x`: everything the proof needs about `L = log x` and `w = L^B`. -/
theorem errors (k : ℕ) (hk : 1 ≤ k) (B L : ℝ) (hB : (k : ℝ) + 1 ≤ B) (hL : 3 ≤ L)
    (h1 : Real.log L ≤ (1 / B) * L ^ (1 / (k : ℝ)))
    (h2 : Real.log L ≤ (1 / Real.sqrt (9 * (k : ℝ) * B)) * L ^ (1 / 2 : ℝ)) :
    L ^ (k - 1) * Real.log (L ^ B) ^ (k - 1) / L ^ B ≤ L ^ (-1 : ℝ) ∧
      Real.exp (-L / (9 * (k : ℝ) * Real.log (L ^ B))) ≤ L ^ (-1 : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : 0 < B := by linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL1
  have hlw : Real.log (L ^ B) = B * Real.log L := Real.log_rpow hL0 B
  constructor
  · -- (B log L)^(k-1) ≤ L^((k-1)/k) ≤ L, and L^(k-1) * L / L^B ≤ L^(-1)
    have ha : B * Real.log L ≤ L ^ (1 / (k : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 hB0.le
      rwa [← mul_assoc, mul_one_div_cancel hB0.ne', one_mul] at this
    have hb : (B * Real.log L) ^ (k - 1) ≤ L := by
      calc (B * Real.log L) ^ (k - 1) ≤ (L ^ (1 / (k : ℝ))) ^ (k - 1) :=
            pow_le_pow_left₀ (by positivity) ha _
        _ = L ^ ((1 / (k : ℝ)) * ((k - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        _ ≤ L ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le hL1.le
            rw [Nat.cast_sub hk, Nat.cast_one, one_div, inv_mul_le_iff₀ hk0]
            linarith
        _ = L := Real.rpow_one L
    rw [hlw, div_le_iff₀ (Real.rpow_pos_of_pos hL0 B)]
    have hc : L ^ (k - 1) * L ≤ L ^ (-1 : ℝ) * L ^ B := by
      rw [← Real.rpow_add hL0, ← pow_succ, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hL1.le
      have : ((k - 1 + 1 : ℕ) : ℝ) = k := by
        rw [Nat.sub_add_cancel hk]
      rw [this]; linarith
    calc L ^ (k - 1) * (B * Real.log L) ^ (k - 1) ≤ L ^ (k - 1) * L :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ L ^ (-1 : ℝ) * L ^ B := hc
  · -- L / (9 k B log L) ≥ log L
    have hs : 0 < Real.sqrt (9 * (k : ℝ) * B) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (9 * (k : ℝ) * B) ^ 2 = 9 * (k : ℝ) * B := Real.sq_sqrt (by positivity)
    have hd : Real.sqrt (9 * (k : ℝ) * B) * Real.log L ≤ L ^ (1 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 hs.le
      rwa [← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at this
    have he : 9 * (k : ℝ) * B * Real.log L ^ 2 ≤ L := by
      have h3 : (Real.sqrt (9 * (k : ℝ) * B) * Real.log L) ^ 2 ≤ (L ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hd 2
      have h4 : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      rw [h4, mul_pow, hsq] at h3
      exact h3
    rw [hlw, Real.rpow_neg hL0.le, Real.rpow_one, ← Real.exp_log (inv_pos.mpr hL0), Real.exp_le_exp,
      Real.log_inv]
    have hden : 0 < 9 * (k : ℝ) * (B * Real.log L) := by positivity
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]
    nlinarith

theorem mainTitch : Titch.MainTitch := by
  intro hD hM k h η hk hh hη
  obtain ⟨B0, hB0⟩ := hD k hk
  set η' : ℝ := min (η / k) (1 / 4) with hη'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hη'0 : 0 < η' := lt_min (div_pos hη hk0) (by norm_num)
  have hη'1 : η' < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη'k : (k : ℝ) * η' ≤ η := by
    have : η' ≤ η / k := min_le_left _ _
    calc (k : ℝ) * η' ≤ k * (η / k) := mul_le_mul_of_nonneg_left this hk0.le
      _ = η := by field_simp
  obtain ⟨K1, x1, h1⟩ := hB0 η' 1 h hη'0 hη'1 le_rfl hh
  obtain ⟨K2, x2, h2⟩ := hM k h hk hh
  set B : ℝ := max B0 ((k : ℝ) + 1) with hB
  have hBk : (k : ℝ) + 1 ≤ B := le_max_right _ _
  have hB0' : 0 < B := by linarith
  -- the conditions on L = log x, all eventual
  have e1 := log_le_eventually (1 / B) (1 / (k : ℝ)) (by positivity) (by positivity)
  have e2 := log_le_eventually (1 / Real.sqrt (9 * (k : ℝ) * B)) (1 / 2)
    (by have : 0 < Real.sqrt (9 * (k : ℝ) * B) := Real.sqrt_pos.mpr (by positivity)
        positivity) (by norm_num)
  have e3 := log_le_eventually (1 / B) (1 / 2) (by positivity) (by norm_num)
  have e4 : ∀ᶠ L : ℝ in atTop, max 3 (((|h| : ℤ) : ℝ) + 1) ≤ L := eventually_ge_atTop _
  have hall := (Real.tendsto_log_atTop.eventually (e1.and (e2.and (e3.and e4)))).and
    (eventually_ge_atTop (max x1 (max x2 1)))
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hall
  refine ⟨max K1 0 + 2 * max K2 0, x0, fun x hx => ?_⟩
  obtain ⟨⟨c1, c2, c3, c4⟩, hxx⟩ := hx0 x hx
  set L : ℝ := Real.log x with hLdef
  have hxx1 : x1 ≤ x := le_trans (le_max_left _ _) hxx
  have hxx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxx
  have hL3 : 3 ≤ L := le_trans (le_max_left _ _) c4
  have hLh : ((|h| : ℤ) : ℝ) + 1 ≤ L := le_trans (le_max_right _ _) c4
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set w : ℝ := L ^ B with hw
  -- the range of w
  have hwB0 : L ^ B0 ≤ w := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hwL : L ≤ w := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hw2 : 2 ≤ w := by linarith
  have hwh : ((|h| : ℤ) : ℝ) < w := by linarith
  have hwexp : w ≤ Real.exp (L ^ (1 / 2 : ℝ)) := by
    rw [hw, ← Real.exp_log (Real.rpow_pos_of_pos hL0 B), Real.exp_le_exp, Real.log_rpow hL0]
    have := mul_le_mul_of_nonneg_left c3 hB0'.le
    rwa [← mul_assoc, mul_one_div_cancel hB0'.ne', one_mul] at this
  -- Theorem thm:divisor
  have hT := h1 x hxx1 (dk k) w (dk_multC k) (fun n _ => (dk_norm k n).le) hwB0 hwexp
  simp only [Nat.cast_one, one_mul] at hT
  -- Lemma lem:dkmodel
  have hMod := h2 x w hxx2 hw2 hwh hwexp
  obtain ⟨g1, g2⟩ := errors k hk B L hBk hL3 c1 c2
  -- the exponents
  have hp1 : L ^ ((k : ℝ) * (1 / 2 + η') - 1) ≤ L ^ ((k : ℝ) / 2 - 1 + η) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
  have hp2 : L ^ (-1 : ℝ) ≤ L ^ ((k : ℝ) / 2 - 1 + η) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
  have hpos : 0 ≤ L ^ ((k : ℝ) / 2 - 1 + η) := Real.rpow_nonneg hL0.le _
  have hx0' : 0 ≤ x := by linarith
  set P : ℂ := ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
    ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt (dk k) ((p : ℤ) + h) with hP
  set S : ℂ := ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt (dk k) ((n : ℤ) + h) with hS
  have t1 : ‖P - S‖ ≤ max K1 0 * x * L ^ ((k : ℝ) / 2 - 1 + η) := by
    calc ‖P - S‖ ≤ K1 * x * L ^ ((k : ℝ) * (1 / 2 + η') - 1) := hT
      _ ≤ max K1 0 * x * L ^ ((k : ℝ) * (1 / 2 + η') - 1) := by
          have : 0 ≤ x * L ^ ((k : ℝ) * (1 / 2 + η') - 1) :=
            mul_nonneg hx0' (Real.rpow_nonneg hL0.le _)
          nlinarith [le_max_left K1 0]
      _ ≤ max K1 0 * x * L ^ ((k : ℝ) / 2 - 1 + η) := by
          have : 0 ≤ max K1 0 * x := mul_nonneg (le_max_right _ _) hx0'
          exact mul_le_mul_of_nonneg_left hp1 this
  have t2 : ‖S - (x : ℂ) * Q k h L‖ ≤ 2 * max K2 0 * x * L ^ ((k : ℝ) / 2 - 1 + η) := by
    have hE : x * L ^ (k - 1) * Real.log w ^ (k - 1) / w +
        x * Real.exp (-L / (9 * (k : ℝ) * Real.log w)) ≤ 2 * (x * L ^ ((k : ℝ) / 2 - 1 + η)) := by
      have a1 : x * L ^ (k - 1) * Real.log w ^ (k - 1) / w ≤ x * L ^ (-1 : ℝ) := by
        have : x * L ^ (k - 1) * Real.log w ^ (k - 1) / w =
            x * (L ^ (k - 1) * Real.log w ^ (k - 1) / w) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left g1 hx0'
      have a2 : x * Real.exp (-L / (9 * (k : ℝ) * Real.log w)) ≤ x * L ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left g2 hx0'
      have a3 : x * L ^ (-1 : ℝ) ≤ x * L ^ ((k : ℝ) / 2 - 1 + η) :=
        mul_le_mul_of_nonneg_left hp2 hx0'
      linarith
    have hE0 : 0 ≤ x * L ^ (k - 1) * Real.log w ^ (k - 1) / w +
        x * Real.exp (-L / (9 * (k : ℝ) * Real.log w)) := by
      have : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
      positivity
    calc ‖S - (x : ℂ) * Q k h L‖
        ≤ K2 * (x * L ^ (k - 1) * Real.log w ^ (k - 1) / w +
            x * Real.exp (-L / (9 * (k : ℝ) * Real.log w))) := hMod
      _ ≤ max K2 0 * (x * L ^ (k - 1) * Real.log w ^ (k - 1) / w +
            x * Real.exp (-L / (9 * (k : ℝ) * Real.log w))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hE0
      _ ≤ max K2 0 * (2 * (x * L ^ ((k : ℝ) / 2 - 1 + η))) :=
          mul_le_mul_of_nonneg_left hE (le_max_right _ _)
      _ = 2 * max K2 0 * x * L ^ ((k : ℝ) / 2 - 1 + η) := by ring
  calc ‖P - (x : ℂ) * Q k h L‖ = ‖(P - S) + (S - (x : ℂ) * Q k h L)‖ := by ring_nf
    _ ≤ ‖P - S‖ + ‖S - (x : ℂ) * Q k h L‖ := norm_add_le _ _
    _ ≤ (max K1 0 + 2 * max K2 0) * x * L ^ ((k : ℝ) / 2 - 1 + η) := by nlinarith [t1, t2]


end OwnerTitchCor
