import CramerPlan

/-!
# Draft (NOT submitted): `CramerPlan.MarkedBound` from `CramerPlan.MarkedTerm`,
`MobPlan.AmpBridge`, `MobPlan.MarkedSplit`, `MobPlan.BandProduct` and `CramerPlan.CzLog`.
lem:amp (i) splits `1_{ϖ ≥ K0}` into `∑_{|T| = K0} F_T`; step 2 turns `f F_T` into the bilinear form except on
the `n` with a band prime of `T` squared dividing `𝔞n + ν` (counted trivially, weight `≤ (2 + Cz) L`);
`MarkedTerm` at `Asv = 1` bounds each `T`; the number of `T` is `≤ (N_* + 1)^{K0} ≤ L^{1/4}`.
-/

namespace MarkedBoundDraft

open Finset

lemma cZ_pos (w : ℝ) : 0 < Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by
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

lemma sum_le_of_bad {s B : Finset ℕ} (g : ℕ → ℝ) (P : ℕ → Prop) (M : ℝ) (hB : B ⊆ s)
    (hmem : ∀ n ∈ s, ¬ P n → n ∈ B) (h0 : ∀ n ∈ s, P n → g n = 0) (hM : ∀ n ∈ s, g n ≤ M) :
    ∑ n ∈ s, g n ≤ M * B.card := by
  rw [← Finset.sum_sdiff hB]
  have h1 : ∑ n ∈ s \ B, g n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_sdiff] at hn
    by_contra hne
    exact hn.2 (hmem n hn.1 (fun hP => hne (h0 n hn.1 hP)))
  rw [h1, zero_add]
  calc ∑ n ∈ B, g n ≤ ∑ n ∈ B, M := Finset.sum_le_sum (fun n hn => hM n (hB hn))
    _ = M * B.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The abstract step: `g = ∑_T F_T` on `I`, `F_T = Fb_T` off a bad set of size `≤ E2`, `|F_T|, |Fb_T| ≤ 1`,
`|d| ≤ M`, and each `∑ d Fb_T` is `≤ E1`. -/
lemma core {ι : Type*} (I : Finset ℕ) (PS : Finset ι) (d : ℕ → ℝ) (g : ℕ → ℂ) (F Fb : ι → ℕ → ℂ)
    (good : ι → ℕ → Prop) (M E1 E2 : ℝ) (hM : 0 ≤ M)
    (hg : ∀ n ∈ I, g n = ∑ T ∈ PS, F T n)
    (hgood : ∀ T ∈ PS, ∀ n ∈ I, good T n → F T n = Fb T n)
    (hF : ∀ T ∈ PS, ∀ n ∈ I, ‖F T n‖ ≤ 1) (hFb : ∀ T ∈ PS, ∀ n ∈ I, ‖Fb T n‖ ≤ 1)
    (hd : ∀ n ∈ I, |d n| ≤ M)
    (h1 : ∀ T ∈ PS, ‖∑ n ∈ I, ((d n : ℝ) : ℂ) * Fb T n‖ ≤ E1)
    (hbad : ∀ T ∈ PS, ∃ B : Finset ℕ, B ⊆ I ∧ (∀ n ∈ I, ¬ good T n → n ∈ B) ∧ (B.card : ℝ) ≤ E2) :
    ‖∑ n ∈ I, ((d n : ℝ) : ℂ) * g n‖ ≤ (PS.card : ℝ) * (E1 + 2 * M * E2) := by
  have hsum : ∑ n ∈ I, ((d n : ℝ) : ℂ) * g n = ∑ T ∈ PS, (∑ n ∈ I, ((d n : ℝ) : ℂ) * Fb T n +
      ∑ n ∈ I, ((d n : ℝ) : ℂ) * (F T n - Fb T n)) := by
    rw [Finset.sum_congr rfl (fun n hn => by rw [hg n hn, Finset.mul_sum])]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hsum]
  refine le_trans (norm_sum_le _ _) ?_
  have hT : ∀ T ∈ PS, ‖∑ n ∈ I, ((d n : ℝ) : ℂ) * Fb T n +
      ∑ n ∈ I, ((d n : ℝ) : ℂ) * (F T n - Fb T n)‖ ≤ E1 + 2 * M * E2 := by
    intro T hT
    obtain ⟨B, hBI, hBmem, hBc⟩ := hbad T hT
    refine le_trans (norm_add_le _ _) ?_
    have h2 : ‖∑ n ∈ I, ((d n : ℝ) : ℂ) * (F T n - Fb T n)‖ ≤ 2 * M * E2 := by
      refine le_trans (norm_sum_le _ _) ?_
      have h3 := sum_le_of_bad (s := I) (B := B)
        (fun n => ‖((d n : ℝ) : ℂ) * (F T n - Fb T n)‖) (good T) (M * 2) hBI hBmem
        (fun n hn hgd => by simp [hgood T hT n hn hgd])
        (fun n hn => by
          show ‖((d n : ℝ) : ℂ) * (F T n - Fb T n)‖ ≤ M * 2
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hFF : ‖F T n - Fb T n‖ ≤ 2 := by
            calc ‖F T n - Fb T n‖ ≤ ‖F T n‖ + ‖Fb T n‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (hF T hT n hn) (hFb T hT n hn)
              _ = 2 := by norm_num
          exact mul_le_mul (hd n hn) hFF (norm_nonneg _) hM)
      calc ∑ n ∈ I, ‖((d n : ℝ) : ℂ) * (F T n - Fb T n)‖ ≤ M * 2 * B.card := h3
        _ ≤ M * 2 * E2 := mul_le_mul_of_nonneg_left hBc (by linarith)
        _ = 2 * M * E2 := by ring
    linarith [h1 T hT]
  calc _ ≤ ∑ T ∈ PS, (E1 + 2 * M * E2) := Finset.sum_le_sum hT
    _ = (PS.card : ℝ) * (E1 + 2 * M * E2) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The thresholds in `x`: `L ≥ 2`, `x^{1/2}/2 ≥ A`, `L^2 e^{-L^κ} ≤ 1`, `L^2 e^{L^θ} ≤ x^{1/2}/2`. -/
lemma eventually_facts (κ θ A : ℝ) (hκ : 0 < κ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → Real.exp 2 ≤ x ∧ A ≤ x ^ (1 / 2 : ℝ) / 2 ∧
      Real.log x ^ (2:ℝ) * Real.exp (-(Real.log x ^ κ)) ≤ 1 ∧
      Real.log x ^ (2:ℝ) * Real.exp (Real.log x ^ θ) ≤ x ^ (1 / 2 : ℝ) / 2 := by
  have ha : ∀ᶠ t : ℝ in Filter.atTop, Real.log t ≤ (1 / 2) * t ^ κ := by
    have h := (isLittleO_log_rpow_atTop hκ).bound (by norm_num : (0:ℝ) < 1 / 2)
    filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with t ht ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at ht
    exact ht
  have hb : ∀ᶠ t : ℝ in Filter.atTop, 4 * t ^ θ ≤ t := by
    have h := (tendsto_rpow_atTop (by linarith : (0:ℝ) < 1 - θ)).eventually_ge_atTop (4:ℝ)
    filter_upwards [h, Filter.eventually_gt_atTop (0:ℝ)] with t ht ht0
    have e : t = t ^ θ * t ^ (1 - θ) := by rw [← Real.rpow_add ht0]; simp
    calc 4 * t ^ θ ≤ t ^ (1 - θ) * t ^ θ :=
          mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg ht0.le _)
      _ = t := by rw [mul_comm, ← e]
  have hc : ∀ᶠ x in Filter.atTop, Real.log x ^ (2:ℝ) ≤ (1 / 2) * x ^ (1 / 4 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1 / 4)).bound
      (by norm_num : (0:ℝ) < 1 / 2)
    filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    exact hx
  have hd : ∀ᶠ x in Filter.atTop, 2 * A ≤ x ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).eventually_ge_atTop _
  have ha' := Real.tendsto_log_atTop.eventually ha
  have hb' := Real.tendsto_log_atTop.eventually hb
  have hall := (((ha'.and hb').and hc).and hd).and (Filter.eventually_ge_atTop (Real.exp 2))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hall
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨⟨⟨⟨hax, hbx⟩, hcx⟩, hdx⟩, hex⟩ := hX x hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hex
  have hL2 : 2 ≤ Real.log x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hex
  have hLpos : 0 < Real.log x := by linarith
  refine ⟨hex, by linarith, ?_, ?_⟩
  · have hL2' : Real.log x ^ (2:ℝ) = Real.exp (Real.log (Real.log x) * 2) :=
      Real.rpow_def_of_pos hLpos _
    rw [hL2', ← Real.exp_add, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hx14 : Real.exp (Real.log x ^ θ) ≤ x ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsq : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    calc Real.log x ^ (2:ℝ) * Real.exp (Real.log x ^ θ)
        ≤ ((1 / 2) * x ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul hcx hx14 (Real.exp_pos _).le
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hxpos.le _))
      _ = x ^ (1 / 2 : ℝ) / 2 := by rw [mul_assoc, hsq]; ring

theorem markedBound_of (hMT : CramerPlan.MarkedTerm) (hAB : MobPlan.AmpBridge)
    (hMS : MobPlan.MarkedSplit) (hBP : MobPlan.BandProduct) (hC : CramerPlan.CzLog) :
    CramerPlan.MarkedBound := by
  intro hCof hV
  obtain ⟨Bm, hBm⟩ := hMT hCof 1 one_pos
  obtain ⟨Cz, hCz⟩ := hC.2
  refine ⟨max Bm 1, ?_⟩
  intro c κ θ θ' fa hc hκ hκθ hθθ' hcon hfa
  have hθ0 : 0 < θ := lt_trans hκ hκθ
  have hθ1 : θ < 1 := by linarith
  have hc1 : (1:ℝ) ≤ c := by linarith
  obtain ⟨K0, hK0, hK⟩ := hBm c κ θ θ' fa hc hκ hθ0 hθθ' hcon hfa
  refine ⟨K0, hK0, ?_⟩
  intro ν hν
  obtain ⟨C1, x1, h1⟩ := hK ν hν
  obtain ⟨Cb, xb, hbp⟩ := hBP hV c κ θ hc hκ hκθ K0 (1 / 4) (by norm_num)
  obtain ⟨xa, hxa⟩ := hAB.2.2.2.1 fa ν κ θ c hfa hκ hc1
  obtain ⟨X0, hX0⟩ := eventually_facts κ θ (|(ν:ℝ)|) hκ hθ0 hθ1
  set Cz' : ℝ := max Cz 0 with hCz'
  have hCz'0 : 0 ≤ Cz' := le_max_right _ _
  refine ⟨|C1| + 10 * (2 + Cz'), max (max x1 xb) (max xa X0), ?_⟩
  intro x hx y hy1 hy2 f w hf hw1 hw2
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxa' : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hX0' : X0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxe, hνx, hfa1, hfa2⟩ := hX0 x hX0'
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have he2 : (1:ℝ) < Real.exp 2 := by have := Real.add_one_le_exp (2:ℝ); linarith
  have hx1' : (1:ℝ) < x := lt_of_lt_of_le he2 hxe
  have hL2 : 2 ≤ Real.log x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hνy : |(ν:ℝ)| ≤ y := le_trans hνx hy1
  have hy0 : 0 ≤ y := le_trans (abs_nonneg _) hνy
  -- w
  have hwL : Real.log x ≤ w := by
    calc Real.log x = Real.log x ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log x ^ (max Bm 1) := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
      _ ≤ w := hw1
  have hwBm : Real.log x ^ Bm ≤ w :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)) hw1
  have hw2' : 2 ≤ w := le_trans hL2 hwL
  have hlogw : Real.log w ≤ Real.log x := by
    have h1' : Real.log w ≤ Real.log x ^ (1 / 2 : ℝ) := by
      calc Real.log w ≤ Real.log (Real.exp (Real.log x ^ (1 / 2 : ℝ))) :=
            Real.log_le_log (by linarith) hw2
        _ = Real.log x ^ (1 / 2 : ℝ) := Real.log_exp _
    have h2' : Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x := by
      calc Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = Real.log x := Real.rpow_one _
    linarith
  have hcz : Rough.cZ w ≤ Cz' * Real.log x := by
    have h1' := hCz w hw2'
    have hlw0 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
    calc Rough.cZ w ≤ Cz * Real.log w := h1'
      _ ≤ Cz' * Real.log w := mul_le_mul_of_nonneg_right (le_max_left _ _) hlw0
      _ ≤ Cz' * Real.log x := mul_le_mul_of_nonneg_left hlogw hCz'0
  -- the bands: a `Dirty.Data` for every `T`
  have hv := hAB.2.2.2.2 x κ θ c hx1' hκ hc1
  choose Xof hXof using fun T => (hv.2.2.2 T).1
  set PS := (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K0 with hPS
  have hcardPS : (PS.card : ℝ) ≤ Real.log x ^ (1 / 4 : ℝ) := by
    have h1' := (hMS.2.2.1 x κ θ c K0).2.1
    have h2' := (hbp x hxb).2.2.1
    calc (PS.card : ℝ) ≤ (((MobPlan.Nstar x κ θ c + 1) ^ K0 : ℕ) : ℝ) := by exact_mod_cast h1'
      _ = ((MobPlan.Nstar x κ θ c : ℝ) + 1) ^ K0 := by push_cast; ring
      _ ≤ _ := h2'
  -- positivity of `𝔞n + ν` on the range
  have hpos_n : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, 0 < (fa : ℤ) * (n : ℤ) + ν := by
    intro n hn
    have hn1 : ⌊y⌋₊ < n := (Finset.mem_Ioc.mp hn).1
    have hyn : y < (n : ℝ) := (Nat.floor_lt hy0).mp hn1
    have hνabs : -(ν:ℝ) ≤ |(ν:ℝ)| := neg_le_abs _
    have hfa' : (1:ℝ) ≤ (fa:ℝ) := by exact_mod_cast hfa
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have : (0:ℝ) < (fa:ℝ) * (n:ℝ) + (ν:ℝ) := by nlinarith
    exact_mod_cast this
  have h0 : 0 ≤ (fa : ℤ) * ((⌊y⌋₊ : ℕ) : ℤ) + ν := by
    have hfl : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
    have hνabs : -(ν:ℝ) ≤ |(ν:ℝ)| := neg_le_abs _
    have hfa' : (1:ℝ) ≤ (fa:ℝ) := by exact_mod_cast hfa
    have hfl0 : (0:ℝ) ≤ (⌊y⌋₊ : ℝ) := Nat.cast_nonneg _
    have h' : (0:ℝ) < (fa:ℝ) * (⌊y⌋₊ : ℝ) + (ν:ℝ) + 1 := by nlinarith
    have h'' : (0:ℤ) < (fa : ℤ) * ((⌊y⌋₊ : ℕ) : ℤ) + ν + 1 := by exact_mod_cast h'
    omega
  -- lem:amp (i) on each `n`
  have hg : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) then
        Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) else 0) =
      ∑ T ∈ PS, f (((fa : ℤ) * (n : ℤ) + ν).toNat) *
        ((Amp.F (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ) := by
    intro n hn
    have hat : Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) = f (((fa : ℤ) * (n : ℤ) + ν).toNat) := by
      unfold Mob.atInt; rw [if_pos (hpos_n n hn)]
    rw [hat, ← Finset.mul_sum]
    have h := hAB.1 x κ θ c hx1'.le hc1 K0 hK0 (((fa : ℤ) * (n : ℤ) + ν).toNat)
    rw [← hPS] at h
    by_cases hk : K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat)
    · rw [if_pos hk] at h
      rw [if_pos hk]
      have e : (∑ T ∈ PS, ((Amp.F (MobPlan.bands x κ θ c) T
          (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ)) = 1 := by
        rw [← Rat.cast_sum, ← h, Rat.cast_one]
      rw [e, mul_one]
    · rw [if_neg hk] at h
      rw [if_neg hk]
      have e : (∑ T ∈ PS, ((Amp.F (MobPlan.bands x κ θ c) T
          (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ)) = 0 := by
        rw [← Rat.cast_sum, ← h, Rat.cast_zero]
      rw [e, mul_zero]
  -- step 2
  have hgood : ∀ T ∈ PS, ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) →
      f (((fa : ℤ) * (n : ℤ) + ν).toNat) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ) =
        TypeI.Fb (Xof T) (EngineEnd.sig f) (MobPlan.gamT x κ θ c T f)
          (((fa : ℤ) * (n : ℤ) + ν).toNat) := by
    intro T hT n _ hns
    have hT1 : 1 ≤ T.card := by rw [(Finset.mem_powersetCard.mp hT).2]; exact hK0
    exact hAB.2.1 x κ θ c hx1'.le hc1 T (Xof T) hT1 (hXof T) f hf _ hns
  have hF : ∀ T ∈ PS, ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      ‖f (((fa : ℤ) * (n : ℤ) + ν).toNat) *
          ((Amp.F (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ)‖ ≤ 1 := by
    intro T hT n _
    have hT1 : 1 ≤ T.card := by rw [(Finset.mem_powersetCard.mp hT).2]; exact hK0
    have h3 := hAB.2.2.1 x κ θ c hx1'.le hc1 T (Xof T) hT1 (hXof T) f hf.2.2
    rw [norm_mul]
    have hq : ‖((Amp.F (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ)‖ ≤ 1 := by
      rcases h3.2.1 (((fa : ℤ) * (n : ℤ) + ν).toNat) with h | h <;> rw [h] <;> simp
    calc _ ≤ 1 * 1 := mul_le_mul (hf.2.2 _) hq (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hFb : ∀ T ∈ PS, ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      ‖TypeI.Fb (Xof T) (EngineEnd.sig f) (MobPlan.gamT x κ θ c T f)
          (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤ 1 := by
    intro T hT n _
    have hT1 : 1 ≤ T.card := by rw [(Finset.mem_powersetCard.mp hT).2]; exact hK0
    exact (hAB.2.2.1 x κ θ c hx1'.le hc1 T (Xof T) hT1 (hXof T) f hf.2.2).1 _
  -- the weight of one term
  have hd : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      |ArithmeticFunction.vonMangoldt n - Cof2.Lw w n| ≤ (2 + Cz') * Real.log x := by
    intro n hn
    have hn2 : n ≤ ⌊2 * y⌋₊ := (Finset.mem_Ioc.mp hn).2
    have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
    have hnr : (n:ℝ) ≤ 2 * x :=
      le_trans (le_trans (Nat.cast_le.mpr hn2) (Nat.floor_le (by linarith))) (by linarith)
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log x := by
      refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
      have h1' : Real.log (n:ℝ) ≤ Real.log (2 * x) :=
        Real.log_le_log (by exact_mod_cast hnpos) hnr
      have h2' : Real.log (2 * x) = Real.log 2 + Real.log x :=
        Real.log_mul (by norm_num) hxpos.ne'
      have h3' : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      linarith
    have hLw0 := Lw_nonneg w n
    have hLw := Lw_le w n
    have hCzL : 0 ≤ Cz' * Real.log x := mul_nonneg hCz'0 hLpos.le
    have e : (2 + Cz') * Real.log x = 2 * Real.log x + Cz' * Real.log x := by ring
    rw [e, abs_le]; constructor <;> linarith
  -- MarkedTerm on each `T`
  have hMT' : ∀ T ∈ PS, ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
        TypeI.Fb (Xof T) (EngineEnd.sig f) (MobPlan.gamT x κ θ c T f)
          (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤ |C1| * y * Real.log x ^ (-(1:ℝ)) := by
    intro T hT
    have hTc : T.card = K0 := (Finset.mem_powersetCard.mp hT).2
    have hT1 : 1 ≤ T.card := by rw [hTc]; exact hK0
    have h3 := hAB.2.2.1 x κ θ c hx1'.le hc1 T (Xof T) hT1 (hXof T) f hf.2.2
    have h := h1 x hx1 y hy1 hy2 T (Xof T) hTc (hXof T) f (MobPlan.gamT x κ θ c T f) w
      hf.2.2 h3.2.2 hwBm hw2
    refine le_trans h ?_
    have hp : 0 ≤ y * Real.log x ^ (-(1:ℝ)) := mul_nonneg hy0 (Real.rpow_nonneg hLpos.le _)
    calc C1 * y * Real.log x ^ (-(1:ℝ)) = C1 * (y * Real.log x ^ (-(1:ℝ))) := by ring
      _ ≤ |C1| * (y * Real.log x ^ (-(1:ℝ))) := mul_le_mul_of_nonneg_right (le_abs_self _) hp
      _ = |C1| * y * Real.log x ^ (-(1:ℝ)) := by ring
  -- the square-divisible `n`, counted trivially (AmpBridge (iv))
  have hbad : ∀ T ∈ PS, ∃ B : Finset ℕ, B ⊆ Ioc ⌊y⌋₊ ⌊2 * y⌋₊ ∧
      (∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
        ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) → n ∈ B) ∧
      (B.card : ℝ) ≤ 2 * ((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) * Real.exp (-(Real.log x ^ κ)) +
        Real.exp (Real.log x ^ θ) := by
    intro T _
    classical
    have hb := hxa x hxa' T ⌊y⌋₊ ⌊2 * y⌋₊ h0
    refine ⟨_, ?_, ?_, hb⟩
    · exact Finset.filter_subset _ _
    · intro n hn hns
      exact Finset.mem_filter.mpr ⟨hn, hns⟩
  have hM0 : 0 ≤ (2 + Cz') * Real.log x := mul_nonneg (by linarith) hLpos.le
  have hmain := core (Ioc ⌊y⌋₊ ⌊2 * y⌋₊) PS
    (fun n => ArithmeticFunction.vonMangoldt n - Cof2.Lw w n)
    (fun n => if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) then
        Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) else 0)
    (fun T n => f (((fa : ℤ) * (n : ℤ) + ν).toNat) *
        ((Amp.F (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat) : ℚ) : ℂ))
    (fun T n => TypeI.Fb (Xof T) (EngineEnd.sig f) (MobPlan.gamT x κ θ c T f)
        (((fa : ℤ) * (n : ℤ) + ν).toNat))
    (fun T n => Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((fa : ℤ) * (n : ℤ) + ν).toNat))
    ((2 + Cz') * Real.log x) (|C1| * y * Real.log x ^ (-(1:ℝ)))
    (2 * ((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) * Real.exp (-(Real.log x ^ κ)) + Real.exp (Real.log x ^ θ))
    hM0 hg hgood hF hFb hd hMT' hbad
  refine le_trans hmain ?_
  -- the bookkeeping
  have hE2 : 2 * ((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) * Real.exp (-(Real.log x ^ κ)) +
      Real.exp (Real.log x ^ θ) ≤
      4 * y * Real.exp (-(Real.log x ^ κ)) + Real.exp (Real.log x ^ θ) := by
    have h1' : ((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) ≤ 2 * y :=
      le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.floor_le (by linarith))
    have := Real.exp_pos (-(Real.log x ^ κ))
    nlinarith
  have hE20 : 0 ≤ 2 * ((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) * Real.exp (-(Real.log x ^ κ)) +
      Real.exp (Real.log x ^ θ) := by positivity
  have hE10 : 0 ≤ |C1| * y * Real.log x ^ (-(1:ℝ)) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hy0) (Real.rpow_nonneg hLpos.le _)
  have hinner : 0 ≤ |C1| * y * Real.log x ^ (-(1:ℝ)) + 2 * ((2 + Cz') * Real.log x) *
      (2 * ((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) * Real.exp (-(Real.log x ^ κ)) +
        Real.exp (Real.log x ^ θ)) := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM0) hE20
    linarith
  have hpow : Real.log x ^ (1 / 4 : ℝ) * Real.log x =
      Real.log x ^ (-(3 / 4 : ℝ)) * Real.log x ^ (2:ℝ) := by
    have e1 : Real.log x ^ (1 / 4 : ℝ) * Real.log x ^ (1:ℝ) = Real.log x ^ ((1 / 4 : ℝ) + 1) :=
      (Real.rpow_add hLpos _ _).symm
    have e2 : Real.log x ^ (-(3 / 4 : ℝ)) * Real.log x ^ (2:ℝ) =
        Real.log x ^ (-(3 / 4 : ℝ) + 2) := (Real.rpow_add hLpos _ _).symm
    rw [Real.rpow_one] at e1
    rw [e1, e2]; norm_num
  have hq1 : Real.log x ^ (1 / 4 : ℝ) * Real.log x ^ (-(1:ℝ)) = Real.log x ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hq0 : 0 ≤ Real.log x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hLpos.le _
  have ha0 : 0 ≤ Real.log x ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hLpos.le _
  have hbe1 : Real.log x ^ (2:ℝ) * Real.exp (-(Real.log x ^ κ)) ≤ 1 := hfa1
  have hbe2 : Real.log x ^ (2:ℝ) * Real.exp (Real.log x ^ θ) ≤ y := le_trans hfa2 hy1
  have h2M : 0 ≤ 2 * ((2 + Cz') * Real.log x) := by linarith
  calc (PS.card : ℝ) * (|C1| * y * Real.log x ^ (-(1:ℝ)) + 2 * ((2 + Cz') * Real.log x) *
        (2 * ((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) * Real.exp (-(Real.log x ^ κ)) +
          Real.exp (Real.log x ^ θ)))
      ≤ Real.log x ^ (1 / 4 : ℝ) * (|C1| * y * Real.log x ^ (-(1:ℝ)) +
          2 * ((2 + Cz') * Real.log x) *
          (2 * ((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) * Real.exp (-(Real.log x ^ κ)) +
            Real.exp (Real.log x ^ θ))) := mul_le_mul_of_nonneg_right hcardPS hinner
    _ ≤ Real.log x ^ (1 / 4 : ℝ) * (|C1| * y * Real.log x ^ (-(1:ℝ)) +
          2 * ((2 + Cz') * Real.log x) *
          (4 * y * Real.exp (-(Real.log x ^ κ)) + Real.exp (Real.log x ^ θ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hE2 h2M)) hq0
    _ = |C1| * y * (Real.log x ^ (1 / 4 : ℝ) * Real.log x ^ (-(1:ℝ))) +
          2 * (2 + Cz') * (Real.log x ^ (1 / 4 : ℝ) * Real.log x) *
          (4 * y * Real.exp (-(Real.log x ^ κ)) + Real.exp (Real.log x ^ θ)) := by ring
    _ = |C1| * y * Real.log x ^ (-(3 / 4 : ℝ)) +
          2 * (2 + Cz') * (Real.log x ^ (-(3 / 4 : ℝ)) * Real.log x ^ (2:ℝ)) *
          (4 * y * Real.exp (-(Real.log x ^ κ)) + Real.exp (Real.log x ^ θ)) := by
        rw [hq1, hpow]
    _ = |C1| * y * Real.log x ^ (-(3 / 4 : ℝ)) +
          2 * (2 + Cz') * Real.log x ^ (-(3 / 4 : ℝ)) *
          (4 * y * (Real.log x ^ (2:ℝ) * Real.exp (-(Real.log x ^ κ))) +
            Real.log x ^ (2:ℝ) * Real.exp (Real.log x ^ θ)) := by ring
    _ ≤ |C1| * y * Real.log x ^ (-(3 / 4 : ℝ)) +
          2 * (2 + Cz') * Real.log x ^ (-(3 / 4 : ℝ)) * (4 * y * 1 + y) := by
        apply add_le_add (le_refl _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hbe1 (by linarith)) hbe2
    _ = (|C1| + 10 * (2 + Cz')) * y * Real.log x ^ (-(3 / 4 : ℝ)) := by ring

end MarkedBoundDraft
