import ModuliPlan
import ModuliAuxScale
import ModuliAuxClassical

/-! proof module, unit: Lean-ready derivation of `ModuliPlan.OneScale` (n25) from `Moduli.CofIn`
and `ModuliPlan.ModelBody`. LOCAL DRAFT ONLY, no gate submission. Fresh namespace `OneScaleDraft`.
Helpers used by name: n29 `ModuliAuxScale` (eventual parameters, witness, phi_le_self, Y0_pos, band_bounds,
eventually_add_mul_rpow_le, eventually_mul_log_le_rpow) and n16 `ModuliAux` (properPrimePowers, L3_real). -/

namespace OneScaleDraft
open Finset Filter ModuliPlan

/-! ## Step 0. The CofIn data: B from the saving A+2, K0 = N+1 from (c, κ', θ) = (2, k κ, 1/4), then C1, x0. -/

theorem cofData_of_cofIn (hcof : Moduli.CofIn) (A κ : ℝ) (hA : 0 < A) (hκ : 0 < κ) :
    ∃ B : ℝ, ∃ N : ℕ, ∀ ν : ℤ, ν ≠ 0 → ∃ C1 x0 : ℝ, CofData ν A κ B N C1 x0 := by
  obtain ⟨B, hB⟩ := hcof (A + 2) (by linarith)
  have hk0 : 0 < k κ := ModuliAuxScale.k_pos hκ
  have hk1 : k κ ≤ 1 / 10 := ModuliAuxScale.k_le_tenth κ
  obtain ⟨K0, hK0, hK⟩ :=
    hB 2 (k κ) (1 / 4) le_rfl (by norm_num) (by norm_num) hk0 (by linarith) (by linarith)
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hK0
  refine ⟨B, N, fun ν hν => ?_⟩
  obtain ⟨C1, x0, hC⟩ := hK ν hν
  exact ⟨C1, x0, hC⟩

/-! ## Step 1. For x large the plan's data (w N κ x, W B x) are admissible, so CofIn bounds the full h-sum. -/

theorem cofIn_sum_eventually {ν : ℤ} {A κ B : ℝ} {N : ℕ} {C1 x0 : ℝ} (hκ : 0 < κ)
    (hC : CofData ν A κ B N C1 x0) :
    ∀ᶠ x : ℝ in atTop,
      ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
        ‖Moduli.Sh (N+1) 2 (w N κ x)
          (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (W B x) n : ℝ)) : ℂ)) ν x h‖ ≤
        C1 * x * Real.log x ^ (-(A+2)) := by
  filter_upwards [eventually_ge_atTop x0, ModuliAuxScale.eventually_parameters N hκ B ν] with x hx0 hpar
  obtain ⟨hband, hWl, hWu, -, -⟩ := hpar
  exact hC x hx0 (w N κ x) (W B x) (ModuliAuxScale.witness N κ x) hband hWl hWu

/-! ## Step 2. Every modulus of the scale lies in CofIn's range `1 ≤ h ≤ ⌊2x⌋₊ + |ν|` (x ≥ 1). -/

theorem moduli_subset_Icc (ν : ℤ) (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    moduli ν N κ x ⊆ Icc 1 (⌊2 * x⌋₊ + ν.natAbs) := by
  intro h hh
  obtain ⟨hIcc, -⟩ := Finset.mem_filter.mp hh
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
  refine Finset.mem_Icc.mpr ⟨h1, ?_⟩
  have hphi : phi N κ x ≤ 2 * x := by
    have := ModuliAuxScale.phi_le_self N κ hx
    linarith
  have : ⌊phi N κ x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_le_floor hphi
  omega

/-! ## Step 3. The prime branch (threshold-free for x ≥ 1). -/

theorem scaleGood_of_prime_value (ν : ℤ) (N : ℕ) (κ x : ℝ) (hx : 1 ≤ x) (h : ℕ)
    (hh : h ∈ moduli ν N κ x) (P : ℕ)
    (hp : Nat.Prime ((((P * h : ℕ) : ℤ) - ν).toNat))
    (h1 : x < (((((P * h : ℕ) : ℤ) - ν : ℤ)) : ℝ))
    (h2 : (((((P * h : ℕ) : ℤ) - ν : ℤ)) : ℝ) ≤ 2 * x) :
    ScaleGood ν N κ x h := by
  set n : ℤ := ((P * h : ℕ) : ℤ) - ν with hn
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hnpos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnpos.le]
  have hY : 1 ≤ Y0 N κ x := by
    unfold Y0
    apply Real.one_le_exp
    apply mul_nonneg (by norm_num)
    unfold sigma w
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _) (by positivity)
  have hYpos : 0 < Y0 N κ x := by linarith
  obtain ⟨hIcc, hlow, -, -⟩ := Finset.mem_filter.mp hh
  have hphi0 : 0 ≤ phi N κ x := div_nonneg hx0 hYpos.le
  have hhphi : (h : ℝ) ≤ phi N κ x :=
    (Nat.le_floor_iff hphi0).mp (Finset.mem_Icc.mp hIcc).2
  have hphix : phi N κ x ≤ x := div_le_self hx0 hY
  have hlow' : x < 2 * Y0 N κ x * h := by
    unfold phi at hlow
    rw [div_div, div_lt_iff₀ (by positivity)] at hlow
    linarith
  refine ⟨n.toNat, hp, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hnpos.le
    rw [this]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    exact ⟨(P : ℤ), by rw [hn]; push_cast; ring⟩
  · rw [hcast]; exact h1
  · rw [hcast]; exact h2
  · rw [hcast]; linarith
  · rw [hcast]; linarith

/-! ## Step 4. The vanishing branch: no prime power among the values gives modelMass ≤ ‖Sh(Λ - Lw W)‖. -/

/-- The tuple type of `Sh (N+1) 2 (w N κ x)`. -/
abbrev Tup (N : ℕ) (κ x : ℝ) : Type := (i : Fin (N+1)) → {p : ℕ // p ∈ Moduli.band 2 (w N κ x i)}

theorem modelMass_le_norm (ν : ℤ) (N : ℕ) (B κ x : ℝ) (h : ℕ)
    (hΛ : ∀ a : Tup N κ x,
      (x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
        (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x) →
      ArithmeticFunction.vonMangoldt (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat) = 0) :
    modelMass ν N B κ x h ≤ ‖Moduli.Sh (N+1) 2 (w N κ x)
      (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (W B x) n : ℝ)) : ℂ)) ν x h‖ := by
  have key : Moduli.Sh (N+1) 2 (w N κ x)
      (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (W B x) n : ℝ)) : ℂ)) ν x h
      = - Moduli.Sh (N+1) 2 (w N κ x) (fun n => ((Moduli.Lw (W B x) n : ℝ) : ℂ)) ν x h := by
    unfold Moduli.Sh
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs with hc
    · beta_reduce; rw [hΛ a hc]; push_cast; ring
    · simp
  rw [key, norm_neg]
  unfold modelMass
  exact Complex.re_le_norm _

/-! ## Step 5. The split of the exceptional set. -/

open Classical in
/-- Moduli all of whose tuple values in `(x, 2x]` have `Λ = 0`. -/
noncomputable def E1 (ν : ℤ) (N : ℕ) (κ x : ℝ) : Finset ℕ :=
  (moduli ν N κ x).filter fun h => ∀ a : Tup N κ x,
    (x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
      (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x) →
    ArithmeticFunction.vonMangoldt (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat) = 0

open Classical in
/-- Moduli with a tuple value in `(x, 2x]` that is a proper prime power. -/
noncomputable def E2 (ν : ℤ) (N : ℕ) (κ x : ℝ) : Finset ℕ :=
  (moduli ν N κ x).filter fun h => ∃ a : Tup N κ x,
    (x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
      (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x) ∧
    IsPrimePow (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat) ∧
    ¬ Nat.Prime (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat)

theorem scaleExc_subset (ν : ℤ) (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    scaleExc ν N κ x ⊆ E1 ν N κ x ∪ E2 ν N κ x := by
  classical
  intro h hh
  obtain ⟨hmod, hng⟩ := Finset.mem_filter.mp hh
  by_cases hall : ∀ a : Tup N κ x,
      (x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
        (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x) →
      ArithmeticFunction.vonMangoldt (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat) = 0
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmod, hall⟩)
  · push Not at hall
    obtain ⟨a, hin, hne⟩ := hall
    have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmod, a, hin, hpp, fun hp => hng ?_⟩)
    exact scaleGood_of_prime_value ν N κ x hx h hmod _ hp hin.1 hin.2

/-! ## Step 6. The count of E1 from CofIn's sum and ModelBody's mass. -/

theorem card_E1_le {ν : ℤ} {N : ℕ} {B κ A x C1 m : ℝ} (hx : 1 < x) (hm : 0 < m)
    (hsum : ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
        ‖Moduli.Sh (N+1) 2 (w N κ x)
          (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (W B x) n : ℝ)) : ℂ)) ν x h‖ ≤
        C1 * x * Real.log x ^ (-(A+2)))
    (hmass : ∀ h ∈ moduli ν N κ x, m * Y0 N κ x * Real.log x ^ (-k κ) ≤ modelMass ν N B κ x h) :
    ((E1 ν N κ x).card : ℝ) ≤ C1 / m * phi N κ x * Real.log x ^ (k κ - A - 2) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hY : 0 < Y0 N κ x := ModuliAuxScale.Y0_pos N κ x
  have hLk : 0 < Real.log x ^ (-k κ) := Real.rpow_pos_of_pos hL _
  set u := m * Y0 N κ x * Real.log x ^ (-k κ) with hu
  have hupos : 0 < u := by positivity
  have h1 : ((E1 ν N κ x).card : ℝ) * u ≤ ∑ h ∈ E1 ν N κ x,
      ‖Moduli.Sh (N+1) 2 (w N κ x)
        (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (W B x) n : ℝ)) : ℂ)) ν x h‖ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro h hh
    obtain ⟨hmod, hall⟩ := Finset.mem_filter.mp hh
    exact (hmass h hmod).trans (modelMass_le_norm ν N B κ x h hall)
  have h2 : ∑ h ∈ E1 ν N κ x,
      ‖Moduli.Sh (N+1) 2 (w N κ x)
        (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (W B x) n : ℝ)) : ℂ)) ν x h‖ ≤
      ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
      ‖Moduli.Sh (N+1) 2 (w N κ x)
        (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (W B x) n : ℝ)) : ℂ)) ν x h‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans (moduli_subset_Icc ν N κ hx.le))
      (fun _ _ _ => norm_nonneg _)
  have h3 : C1 * x * Real.log x ^ (-(A+2)) =
      u * (C1 / m * phi N κ x * Real.log x ^ (k κ - A - 2)) := by
    have hx' : x = phi N κ x * Y0 N κ x := by unfold phi; field_simp
    have hr : Real.log x ^ (-(A+2)) = Real.log x ^ (k κ - A - 2) * Real.log x ^ (-k κ) := by
      rw [← Real.rpow_add hL]; ring_nf
    rw [hr, hu]
    nth_rewrite 1 [hx']
    field_simp
  have h4 := h1.trans (h2.trans hsum)
  rw [h3, mul_comm] at h4
  exact le_of_mul_le_mul_left h4 hupos

/-! ## Step 7. The count of E2: h is determined by (P, n), P = ∏ a_i ≤ e^{2σ}, n a proper prime power ≤ 2x. -/

theorem prod_le_exp_two_sigma (N : ℕ) (κ x : ℝ) (a : Tup N κ x) :
    1 ≤ ∏ i, (a i).1 ∧ ((∏ i, (a i).1 : ℕ) : ℝ) ≤ Real.exp (2 * sigma N κ x) := by
  constructor
  · apply Nat.one_le_iff_ne_zero.mpr
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact ((Finset.mem_filter.mp (a i).2).2.1).ne_zero
  · rw [Nat.cast_prod, sigma, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
    intro i _
    exact (ModuliAuxScale.band_bounds (a i).2).2

theorem card_E2_le (ν : ℤ) (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ((E2 ν N κ x).card : ℝ) ≤
      Real.exp (2 * sigma N κ x) * (Real.sqrt (2 * x) * Real.log (2 * x) / Real.log 2) := by
  classical
  set M : ℕ := ⌊2 * x⌋₊ with hM
  set T : ℕ := ⌊Real.exp (2 * sigma N κ x)⌋₊ with hT
  have hsub : E2 ν N κ x ⊆ ((Icc 1 T) ×ˢ (ModuliAux.properPrimePowers M)).image
      (fun q : ℕ × ℕ => (((q.2 : ℤ) + ν).toNat) / q.1) := by
    intro h hh
    obtain ⟨-, a, ⟨hlo, hhi⟩, hpp, hnp⟩ := Finset.mem_filter.mp hh
    set P : ℕ := ∏ i, (a i).1 with hP
    obtain ⟨hP1, hPe⟩ := prod_le_exp_two_sigma N κ x a
    set v : ℤ := ((P * h : ℕ) : ℤ) - ν with hv
    have hvpos : 0 < v := by
      have : (0 : ℝ) < (v : ℝ) := by linarith
      exact_mod_cast this
    have hvn : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hvpos.le
    refine Finset.mem_image.mpr ⟨(P, v.toNat), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hP1, Nat.le_floor hPe⟩
    · simp only [ModuliAux.properPrimePowers, Finset.mem_filter, Finset.mem_Icc]
      obtain ⟨p, j, hp, hj, hpj⟩ := (isPrimePow_nat_iff _).mp hpp
      refine ⟨⟨hpp.one_lt.le, Nat.le_floor ?_⟩, p, j, hp, ?_, hpj.symm⟩
      · have : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by rw [← Int.cast_natCast, hvn]
        rw [this]; exact hhi
      · rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · exfalso
          have : j = 1 := by omega
          rw [this, pow_one] at hpj
          exact hnp (hpj ▸ hp)
        · exact hj2
    · show ((((v.toNat : ℕ) : ℤ) + ν).toNat) / P = h
      rw [hvn, hv, sub_add_cancel, Int.toNat_natCast]
      exact Nat.mul_div_cancel_left h (by omega)
  have hcard : (E2 ν N κ x).card ≤ T * (ModuliAux.properPrimePowers M).card := by
    calc (E2 ν N κ x).card
        ≤ (((Icc 1 T) ×ˢ (ModuliAux.properPrimePowers M)).image
            (fun q : ℕ × ℕ => (((q.2 : ℤ) + ν).toNat) / q.1)).card := Finset.card_le_card hsub
      _ ≤ ((Icc 1 T) ×ˢ (ModuliAux.properPrimePowers M)).card := Finset.card_image_le
      _ = T * (ModuliAux.properPrimePowers M).card := by
          rw [Finset.card_product, Nat.card_Icc]; congr 1
  have hM2 : 2 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMle : (M : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hTle : (T : ℝ) ≤ Real.exp (2 * sigma N κ x) := Nat.floor_le (Real.exp_pos _).le
  have hppp := ModuliAux.L3_real M hM2
  have hsq : Real.sqrt (M : ℝ) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hMle
  have hlg : Real.log (M : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hMpos hMle
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hPPPle : ((ModuliAux.properPrimePowers M).card : ℝ) ≤
      Real.sqrt (2 * x) * Real.log (2 * x) / Real.log 2 := by
    refine hppp.trans ?_
    apply div_le_div_of_nonneg_right _ hl2.le
    exact mul_le_mul hsq hlg hlogM (Real.sqrt_nonneg _)
  calc ((E2 ν N κ x).card : ℝ) ≤ (T : ℝ) * ((ModuliAux.properPrimePowers M).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ Real.exp (2 * sigma N κ x) * (Real.sqrt (2 * x) * Real.log (2 * x) / Real.log 2) :=
        mul_le_mul hTle hPPPle (Nat.cast_nonneg _) (Real.exp_pos _).le

/-! ## Step 8. The E2 bound is eventually below φ L^{k-A-2}. -/

theorem sigma_eq (N : ℕ) (κ x : ℝ) :
    sigma N κ x = (∑ i : Fin (N+1), (16 : ℝ) ^ i.val) * Real.log x ^ k κ := by
  unfold sigma w
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem E2_small (N : ℕ) (κ A : ℝ) (hκ : 0 < κ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (2 * sigma N κ x) * (Real.sqrt (2 * x) * Real.log (2 * x) / Real.log 2) ≤
        phi N κ x * Real.log x ^ (k κ - A - 2) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i : Fin (N+1), (16 : ℝ) ^ i.val := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 2 * Real.sqrt 2 / Real.log 2 := ⟨_, rfl⟩
  have hk1 : k κ < 1 := ModuliAuxScale.k_lt_one κ
  have hk0 : 0 < k κ := ModuliAuxScale.k_pos hκ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  -- the whole comparison, in t = log x
  have hev : ∀ᶠ t : ℝ in atTop,
      Real.log c0 + 7 / 2 * (S * t ^ k κ) + Real.log t * (A + 3) ≤ t / 2 := by
    filter_upwards [ModuliAuxScale.eventually_add_mul_rpow_le hk1 one_pos (7 / 2 * S) (Real.log c0)
        (by norm_num : (0 : ℝ) < 1 / 4),
      ModuliAuxScale.eventually_mul_log_le_rpow one_pos (4 * (A + 3))] with t h1 h2
    rw [Real.rpow_one] at h1 h2
    have e1 : 7 / 2 * S * t ^ k κ = 7 / 2 * (S * t ^ k κ) := by ring
    have e2 : 4 * (A + 3) * Real.log t = 4 * (Real.log t * (A + 3)) := by ring
    linarith
  filter_upwards [Real.tendsto_log_atTop.eventually hev,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with x hx hL1 hx0
  obtain ⟨t, rfl⟩ : ∃ t, x = Real.exp t := ⟨Real.log x, (Real.exp_log hx0).symm⟩
  rw [Real.log_exp] at hx hL1 ⊢
  have htpos : 0 < t := by linarith
  have hsig : sigma N κ (Real.exp t) = S * t ^ k κ := by
    rw [sigma_eq, Real.log_exp, ← hS]
  have hphi : phi N κ (Real.exp t) = Real.exp (t - 3 / 2 * (S * t ^ k κ)) := by
    rw [phi, Y0, hsig, Real.exp_sub]
  have hsqrt : Real.sqrt (2 * Real.exp t) = Real.sqrt 2 * Real.exp (t / 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.exp_half]
  have hlog2x : Real.log (2 * Real.exp t) ≤ 2 * t := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]; linarith
  have hkey : c0 * t ^ (A + 3) * Real.exp (2 * (S * t ^ k κ) + t / 2) ≤
      Real.exp (t - 3 / 2 * (S * t ^ k κ)) := by
    have e1 : c0 = Real.exp (Real.log c0) := (Real.exp_log hc0pos).symm
    have e2 : t ^ (A + 3) = Real.exp (Real.log t * (A + 3)) := Real.rpow_def_of_pos htpos _
    rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have htA : 0 < t ^ (A + 3) := Real.rpow_pos_of_pos htpos _
  have hpow : t / t ^ (A + 3) ≤ t ^ (k κ - A - 2) := by
    rw [show k κ - A - 2 = (k κ + 1) - (A + 3) by ring, Real.rpow_sub htpos]
    apply div_le_div_of_nonneg_right _ htA.le
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ (k κ + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  rw [hsig, hphi, hsqrt]
  calc Real.exp (2 * (S * t ^ k κ)) *
        (Real.sqrt 2 * Real.exp (t / 2) * Real.log (2 * Real.exp t) / Real.log 2)
      ≤ Real.exp (2 * (S * t ^ k κ)) * (Real.sqrt 2 * Real.exp (t / 2) * (2 * t) / Real.log 2) := by
        gcongr
    _ = (c0 * t ^ (A + 3) * Real.exp (2 * (S * t ^ k κ) + t / 2)) * (t / t ^ (A + 3)) := by
        rw [hc0, Real.exp_add]; field_simp
    _ ≤ Real.exp (t - 3 / 2 * (S * t ^ k κ)) * (t / t ^ (A + 3)) :=
        mul_le_mul_of_nonneg_right hkey (div_nonneg htpos.le htA.le)
    _ ≤ Real.exp (t - 3 / 2 * (S * t ^ k κ)) * t ^ (k κ - A - 2) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

/-! ## Step 9. Assembly. -/

theorem oneScale : OneScale := by
  intro hcof hmod ν hν A κ hA hκ
  obtain ⟨B, N, hBN⟩ := cofData_of_cofIn hcof A κ hA hκ
  obtain ⟨C1, x0, hC⟩ := hBN ν hν
  obtain ⟨m, xm, hm0, -, hmb⟩ := hmod ν hν κ hκ B N
  set C := max C1 0 / m + 1 with hCdef
  have hCpos : 0 < C := by
    have : 0 ≤ max C1 0 / m := div_nonneg (le_max_right _ _) hm0.le
    linarith
  have hev : ∀ᶠ x : ℝ in atTop,
      ((scaleExc ν N κ x).card : ℝ) ≤ C * phi N κ x * Real.log x ^ (k κ - A - 2) := by
    filter_upwards [cofIn_sum_eventually hκ hC, eventually_ge_atTop xm, eventually_gt_atTop (1 : ℝ),
      E2_small N κ A hκ hA] with x hsum hxm' hx1 hE2
    have hE1 := card_E1_le hx1 hm0 hsum (hmb x hxm')
    have hE2' := (card_E2_le ν N κ hx1.le).trans hE2
    have hsub := Finset.card_le_card (scaleExc_subset ν N κ hx1.le)
    have hun := Finset.card_union_le (E1 ν N κ x) (E2 ν N κ x)
    have hnn : 0 ≤ phi N κ x * Real.log x ^ (k κ - A - 2) :=
      mul_nonneg (div_nonneg (by linarith) (ModuliAuxScale.Y0_pos N κ x).le)
        (Real.rpow_nonneg (Real.log_nonneg hx1.le) _)
    have hC1 : C1 / m ≤ max C1 0 / m := div_le_div_of_nonneg_right (le_max_left _ _) hm0.le
    calc ((scaleExc ν N κ x).card : ℝ) ≤ (E1 ν N κ x).card + (E2 ν N κ x).card := by
          exact_mod_cast hsub.trans hun
      _ ≤ C1 / m * phi N κ x * Real.log x ^ (k κ - A - 2) +
            phi N κ x * Real.log x ^ (k κ - A - 2) := add_le_add hE1 hE2'
      _ ≤ C * phi N κ x * Real.log x ^ (k κ - A - 2) := by
          rw [hCdef]
          nlinarith [mul_le_mul_of_nonneg_right hC1 hnn]
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N, C, max a 2, hCpos, le_max_right _ _, fun x hx => ha x (le_trans (le_max_left _ _) hx)⟩

end OneScaleDraft
