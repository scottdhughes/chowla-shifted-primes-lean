import WCramPlan

/-! Draft: the root of `Weighted.MainWCram` (step (6) of the top-level audit's route;
generalises `CramerRoot.main_of` of Cramer). From `WCPlan.RangeBound` (one dyadic range),
`WPlan.DyadicW` (the dyadic step with terms bounded by `M` on `n ≤ x^{1/2}`), `WPlan.DensityTotal`
(`Z ≥ e^{−E0} (L/log 2)^δ`, so the right side is `≥ e^{−E0} x L^{−1}`), `WPlan.DCFacts` (`d_C` is `MultNN`, so
`Trunc.DCClass` gives `d_C(m) ≤ A2(1/8) m^{1/8}`), `WCPlan.PrimePowers` and `WCPlan.CZLog`
(`Λ_w ≤ cZ(w) ≤ D L` for `w ≤ exp(L^{1/2}) ≤ e^L`). `B0` is the `B` of `RangeBound` (depends on `C` only).
Gate shape: `pg lean <MainWCram> --uses <RangeBound> --uses <DyadicW> --uses <DensityTotal> --uses <DCFacts>
--uses <PrimePowers> --uses <CZLog> --file WCRootW1272.lean --module WCRootW1272 --decl WCRootW1272.main_of`. -/

namespace WCRootW1272

open Finset Filter

lemma cZ_pos (w : ℝ) : 0 < Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by
    have := (Finset.mem_filter.mp hp).2.two_le
    exact_mod_cast this
  apply div_pos <;> linarith

lemma Lw_nonneg (w : ℝ) (n : ℕ) : 0 ≤ Cof2.Lw w n := by
  unfold Cof2.Lw
  apply mul_nonneg (cZ_pos w).le
  unfold ArcsMS.RZ; split_ifs <;> norm_num

lemma Lw_le (w : ℝ) (n : ℕ) : Cof2.Lw w n ≤ Rough.cZ w := by
  unfold Cof2.Lw
  have h1 : ArcsMS.RZ w n ≤ 1 := by unfold ArcsMS.RZ; split_ifs <;> norm_num
  calc Rough.cZ w * ArcsMS.RZ w n ≤ Rough.cZ w * 1 := mul_le_mul_of_nonneg_left h1 (cZ_pos w).le
    _ = Rough.cZ w := by ring

/-- The values `f(𝔞n + ν)` for `n ≤ x` (omitted when `𝔞n + ν ≤ 0`): `|f| ≤ F ≤ d_C ≤ A m^{1/8}` and
`𝔞n + ν ≤ (𝔞 + |ν|) x`. -/
lemma atInt_growth (f : ℕ → ℂ) (F : ℕ → ℝ) (C : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hfF : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ F n) (hFC : ∀ n : ℕ, 1 ≤ n → F n ≤ (TypeI.tau C n : ℝ))
    (hgr : ∀ n : ℕ, 1 ≤ n → (TypeI.tau C n : ℝ) ≤ A * (n : ℝ) ^ (1 / 8 : ℝ))
    (fa : ℕ) (ν : ℤ) (x : ℝ) (hx : 1 ≤ x) (n : ℕ) (hn : (n : ℝ) ≤ x) :
    ‖Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ ≤ A * (((fa : ℝ) + |(ν : ℝ)|) * x) ^ (1 / 8 : ℝ) := by
  unfold Mob.atInt
  split_ifs with hpos
  · have hN1 : 1 ≤ ((fa : ℤ) * (n : ℤ) + ν).toNat := by omega
    have hcast : ((((fa : ℤ) * (n : ℤ) + ν).toNat : ℕ) : ℝ) = (fa : ℝ) * n + ν := by
      have : (((fa : ℤ) * (n : ℤ) + ν).toNat : ℤ) = (fa : ℤ) * (n : ℤ) + ν :=
        Int.toNat_of_nonneg hpos.le
      exact_mod_cast this
    have hNle : ((((fa : ℤ) * (n : ℤ) + ν).toNat : ℕ) : ℝ) ≤ ((fa : ℝ) + |(ν : ℝ)|) * x := by
      rw [hcast]
      have h1 : (fa : ℝ) * n ≤ (fa : ℝ) * x := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
      have h2 : (ν : ℝ) ≤ |(ν : ℝ)| := le_abs_self _
      have h3 : |(ν : ℝ)| ≤ |(ν : ℝ)| * x := le_mul_of_one_le_right (abs_nonneg _) hx
      nlinarith
    calc ‖f (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤ F (((fa : ℤ) * (n : ℤ) + ν).toNat) := hfF _ hN1
      _ ≤ (TypeI.tau C (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℝ) := hFC _ hN1
      _ ≤ A * ((((fa : ℤ) * (n : ℤ) + ν).toNat : ℕ) : ℝ) ^ (1 / 8 : ℝ) := hgr _ hN1
      _ ≤ A * (((fa : ℝ) + |(ν : ℝ)|) * x) ^ (1 / 8 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hA
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hNle (by norm_num)
  · rw [norm_zero]
    have hq : 0 ≤ ((fa : ℝ) + |(ν : ℝ)|) * x := by positivity
    exact mul_nonneg hA (Real.rpow_nonneg hq _)

/-- For large `x`: `x ≥ e^2` and `Kc L^2 ≤ x^{3/8}`. -/
lemma large_x (Kc : ℝ) (hKc : 0 < Kc) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → Real.exp 2 ≤ x ∧ Kc * Real.log x ^ (2 : ℝ) ≤ x ^ (3 / 8 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 3 / 8)).bound
    (show (0 : ℝ) < 1 / Kc by positivity)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp
    (h.and (Filter.eventually_ge_atTop (Real.exp 2)))
  refine ⟨X1, fun x hx => ?_⟩
  obtain ⟨hb, hxe⟩ := hX1 x hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hL : 0 ≤ Real.log x := by
    have : (1 : ℝ) ≤ x := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith) hxe
    exact Real.log_nonneg this
  refine ⟨hxe, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL _),
    abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hb
  have := mul_le_mul_of_nonneg_left hb hKc.le
  rwa [← mul_assoc, mul_one_div_cancel hKc.ne', one_mul] at this

/-- `a L x^{1/8} x^{1/2} ≤ x W` once `W ≥ e^{−E0} L^{−1}` and `(a e^{E0} + 1) L^2 ≤ x^{3/8}`. -/
lemma small_absorb (a L x W E0 : ℝ) (_ha : 0 ≤ a) (hL : 0 < L) (hx : 0 < x)
    (hW : Real.exp (-E0) * L ^ (-1 : ℝ) ≤ W)
    (hK : (a * Real.exp E0 + 1) * L ^ (2 : ℝ) ≤ x ^ (3 / 8 : ℝ)) :
    a * L * (x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ)) ≤ x * W := by
  have hL2 : L ^ (2 : ℝ) = L * L := by rw [Real.rpow_two, sq]
  have hsplit : x = x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
  have hLinv : L ^ (-1 : ℝ) = L⁻¹ := Real.rpow_neg_one L
  set s : ℝ := x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ) with hs_def
  have hs : 0 ≤ s := by positivity
  have hE : 0 < Real.exp E0 := Real.exp_pos _
  have h1 : a * Real.exp E0 * (L * L) ≤ x ^ (3 / 8 : ℝ) := by
    rw [hL2] at hK
    nlinarith [mul_pos hL hL]
  have hfac : 0 ≤ s * (Real.exp (-E0) * L⁻¹) := by positivity
  calc a * L * s = (a * Real.exp E0 * (L * L)) * (s * (Real.exp (-E0) * L⁻¹)) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ x ^ (3 / 8 : ℝ) * (s * (Real.exp (-E0) * L⁻¹)) := mul_le_mul_of_nonneg_right h1 hfac
    _ = x * (Real.exp (-E0) * L ^ (-1 : ℝ)) := by
        rw [hLinv]
        conv_rhs => rw [hsplit]
        ring
    _ ≤ x * W := mul_le_mul_of_nonneg_left hW hx.le

/-- `Z ≥ e^{−E0} (L/log 2)^δ` gives `W = L^{−1−δ/2+η} Z ≥ e^{−E0} L^{−1}` (`δ ≥ 0`, `η > 0`, `L ≥ 1`). -/
lemma W_lower (L δ η E0 Z : ℝ) (hL : 1 ≤ L) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hZ : Real.exp (-E0) * (L / Real.log 2) ^ δ ≤ Z) :
    Real.exp (-E0) * L ^ (-1 : ℝ) ≤ L ^ (-1 - δ / 2 + η) * Z := by
  have hLpos : 0 < L := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hmono : L ^ δ ≤ (L / Real.log 2) ^ δ := by
    apply Real.rpow_le_rpow hLpos.le _ hδ
    rw [le_div_iff₀ hl2]
    nlinarith
  have hZ' : Real.exp (-E0) * L ^ δ ≤ Z :=
    le_trans (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le) hZ
  have h1 : L ^ (-1 : ℝ) ≤ L ^ (-1 - δ / 2 + η) * L ^ δ := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hp : 0 ≤ L ^ (-1 - δ / 2 + η) := Real.rpow_nonneg hLpos.le _
  calc Real.exp (-E0) * L ^ (-1 : ℝ) ≤ Real.exp (-E0) * (L ^ (-1 - δ / 2 + η) * L ^ δ) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = L ^ (-1 - δ / 2 + η) * (Real.exp (-E0) * L ^ δ) := by ring
    _ ≤ L ^ (-1 - δ / 2 + η) * Z := mul_le_mul_of_nonneg_left hZ' hp

/-- The root: `Weighted.MainWCram` from the six statements. -/
theorem main_of (hR : WCPlan.RangeBound) (hDy : WPlan.DyadicW) (hDT : WPlan.DensityTotal)
    (hF1 : WPlan.DCFacts) (hP : WCPlan.PrimePowers) (hCZ : WCPlan.CZLog) : Weighted.MainWCram := by
  intro hBody2 hBrun hDCC hDCM hV C hC
  obtain ⟨B, hB⟩ := hR hBody2 hBrun hDCC hDCM hV C hC
  refine ⟨B, ?_⟩
  intro E0 η fa ν hE0 hη hηh hfa hν
  obtain ⟨K5, x5, h5⟩ := hB E0 η fa ν hE0 hη hηh hfa hν
  obtain ⟨Dz, hDz⟩ := hCZ
  obtain ⟨A1, A2, _, _, hcls⟩ := hDCC C hC
  have hdC := hcls (fun n => (TypeI.tau C n : ℝ)) (hF1.2.2.2.2.2 C) (fun n _ => le_refl _)
  set A8 : ℝ := max (A2 (1 / 8)) 0 with hA8def
  have hA8 : 0 ≤ A8 := le_max_right _ _
  have hgr : ∀ n : ℕ, 1 ≤ n → (TypeI.tau C n : ℝ) ≤ A8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    intro n hn
    calc (TypeI.tau C n : ℝ) ≤ A2 (1 / 8) * (n : ℝ) ^ (1 / 8 : ℝ) := hdC.2.2 (1 / 8) (by norm_num) n hn
      _ ≤ A8 * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set Dz' : ℝ := max Dz 0 with hDz'def
  have hDz' : 0 ≤ Dz' := le_max_right _ _
  set Q : ℝ := (fa : ℝ) + |(ν : ℝ)| with hQdef
  have hQ : 0 ≤ Q := by positivity
  set a : ℝ := (3 + Dz') * (A8 * Q ^ (1 / 8 : ℝ)) with hadef
  have ha : 0 ≤ a := by positivity
  obtain ⟨X1, hX1⟩ := large_x (a * Real.exp E0 + 1) (by positivity)
  refine ⟨K5 + 1, max x5 X1, ?_⟩
  intro x hx F δ f w hFnn hFC hδ0 hδC hDen hf hfF hw1 hw2
  have hx5 : x5 ≤ x := le_trans (le_max_left _ _) hx
  have hxX1 : X1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hxe2, hlarge⟩ := hX1 x hxX1
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe2
  have he2 : (1 : ℝ) + 2 ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx2 : 2 < x := by linarith
  have hL2 : 2 ≤ Real.log x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe2
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  set Z : ℝ := Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) with hZdef
  set W : ℝ := L ^ (-1 - δ / 2 + η) * Z with hWdef
  have hWlow : Real.exp (-E0) * L ^ (-1 : ℝ) ≤ W :=
    W_lower L δ η E0 Z hL1 hδ0 hη (hDT F δ E0 x hFnn.2.2 hx2 hDen)
  -- `cZ(w) ≤ Dz' L`: `w ≤ exp(L^{1/2}) ≤ e^L`
  have hwL : w ≤ Real.exp L := by
    have h2 : L ^ (1 / 2 : ℝ) ≤ L := by
      calc L ^ (1 / 2 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = L := Real.rpow_one L
    exact hw2.trans (Real.exp_le_exp.mpr h2)
  have hcz : Rough.cZ w ≤ Dz' * L := by
    calc Rough.cZ w ≤ Dz * L := hDz L w hL1 hwL
      _ ≤ Dz' * L := mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le
  -- notation
  set g : ℕ → ℂ := fun n => Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) with hg
  set G : ℝ := A8 * (Q * x) ^ (1 / 8 : ℝ) with hGdef
  have hG0 : 0 ≤ G := mul_nonneg hA8 (Real.rpow_nonneg (by positivity) _)
  have hgG : ∀ n : ℕ, (n : ℝ) ≤ x → ‖g n‖ ≤ G := fun n hn =>
    atInt_growth f F C A8 hA8 hfF hFC hgr fa ν x hx1 n hn
  set t : ℕ → ℂ := fun n =>
    (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) * g n with ht
  set M : ℝ := (1 + Dz') * L * G with hM
  have hM0 : 0 ≤ M := by positivity
  -- each term of `t` is at most `M` for `n ≤ x`
  have htle : ∀ n : ℕ, (n : ℝ) ≤ x → ‖t n‖ ≤ M := by
    intro n hn
    simp only [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ L := by
      refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; simp only [Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast hpos) hn
    have hLw0 := Lw_nonneg w n
    have hLw := Lw_le w n
    have habs : |ArithmeticFunction.vonMangoldt n - Cof2.Lw w n| ≤ (1 + Dz') * L := by
      rw [abs_le]; constructor <;> nlinarith
    calc |ArithmeticFunction.vonMangoldt n - Cof2.Lw w n| * ‖g n‖ ≤ ((1 + Dz') * L) * G :=
          mul_le_mul habs (hgG n hn) (norm_nonneg _) (by positivity)
      _ = M := by rw [hM]
  have hsmall : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (1 / 2 : ℝ) → ‖t n‖ ≤ M := by
    intro n _ hn
    have hsq : x ^ (1 / 2 : ℝ) ≤ x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact htle n (hn.trans hsq)
  -- the ranges, by `RangeBound`
  have hrange : ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → 2 * y ≤ x →
      ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, t n‖ ≤ (K5 * W) * y := by
    intro y hy1 hy2
    have hy0 : 0 ≤ y := le_trans (div_nonneg (Real.rpow_nonneg hxpos.le _) (by norm_num)) hy1
    have hyx : y ≤ x := by linarith
    have hb := h5 x hx5 y hy1 hyx F δ f w hFnn hFC hδ0 hδC hDen hf hfF hw1 hw2
    calc ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, t n‖ ≤ K5 * y * L ^ (-1 - δ / 2 + η) * Z := hb
      _ = (K5 * W) * y := by rw [hWdef]; ring
  have hdy := hDy t x (K5 * W) M hx1 hM0 hsmall hrange
  -- prime powers
  have hpp : ‖∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖ ≤ G * (2 * x ^ (1 / 2 : ℝ) * L) := by
    refine le_trans (norm_sum_le _ _) ?_
    have h1 : ∀ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖ ≤ G * ArithmeticFunction.vonMangoldt n := by
      intro n hn
      have hnx : (n : ℝ) ≤ x :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
          (Nat.floor_le hxpos.le)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc ArithmeticFunction.vonMangoldt n * ‖g n‖ ≤ ArithmeticFunction.vonMangoldt n * G :=
            mul_le_mul_of_nonneg_left (hgG n hnx) ArithmeticFunction.vonMangoldt_nonneg
        _ = _ := by ring
    refine le_trans (Finset.sum_le_sum h1) ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hG0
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
    apply mul_le_mul _ hlog1 hlog0 (by positivity)
    linarith
  -- the prime sum is the `Λ` sum minus the prime powers
  have hsplit : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * g p =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n -
        ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime, add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hdiff : ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n -
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * g n = ∑ n ∈ Icc 1 ⌊x⌋₊, t n := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [ht]
    push_cast
    ring
  have hgoal : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * g p -
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * g n =
      ∑ n ∈ Icc 1 ⌊x⌋₊, t n - ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n := by
    rw [hsplit, ← hdiff]; ring
  -- the small terms: `(3 + Dz') L G x^{1/2} ≤ x W`
  have hGx : G = A8 * Q ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) := by
    rw [hGdef, Real.mul_rpow hQ hxpos.le]; ring
  have habs := small_absorb a L x W E0 ha hLpos hxpos hWlow hlarge
  have hsmallx : M * x ^ (1 / 2 : ℝ) + G * (2 * x ^ (1 / 2 : ℝ) * L) ≤ x * W := by
    have he : M * x ^ (1 / 2 : ℝ) + G * (2 * x ^ (1 / 2 : ℝ) * L) =
        a * L * (x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ)) := by
      rw [hM, hGx, hadef]; ring
    rw [he]; exact habs
  have key : ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * g p -
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * g n‖ ≤ (K5 + 1) * x * W := by
    rw [hgoal]
    calc ‖∑ n ∈ Icc 1 ⌊x⌋₊, t n - ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖
        ≤ ‖∑ n ∈ Icc 1 ⌊x⌋₊, t n‖ + ‖∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖ := norm_sub_le _ _
      _ ≤ (M * x ^ (1 / 2 : ℝ) + K5 * W * x) + G * (2 * x ^ (1 / 2 : ℝ) * L) := add_le_add hdy hpp
      _ ≤ x * W + K5 * W * x := by linarith
      _ = (K5 + 1) * x * W := by ring
  calc _ ≤ (K5 + 1) * x * W := key
    _ = (K5 + 1) * x * Real.log x ^ (-1 - δ / 2 + η) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) := by
        rw [hWdef, hZdef]; ring

end WCRootW1272
