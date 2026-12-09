import OmFinalGConv1626

namespace OmFinalProducts1626

open Finset Filter Topology OmFinalGConv1626

/-- Uniform in alpha on the whole half-open interval, and valid at nonprime q too. -/
theorem gfac_sub_one_bound (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a < 3)
    (q : ℕ) (hq : 5 ≤ q) :
    |OmegaSD.gfac a q - 1| ≤ (56 * Real.exp 3) / (q : ℝ) ^ 2 := by
  have h := log_gfac_bound a ha0 ha3 q (by omega)
  have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (25 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hi : ((q : ℝ) ^ 2)⁻¹ ≤ 1 / 25 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 25) hq2
  have h3 : |Real.log (OmegaSD.gfac a q)| ≤ 3 := by nlinarith
  have he := OmegaSDPf_Value.abs_exp_sub_one_le' (Real.log (OmegaSD.gfac a q))
  rw [Real.exp_log (gfac_pos a ha0 ha3 q (by omega))] at he
  calc |OmegaSD.gfac a q - 1| ≤
      |Real.log (OmegaSD.gfac a q)| * Real.exp |Real.log (OmegaSD.gfac a q)| := he
    _ ≤ (56 * ((q : ℝ) ^ 2)⁻¹) * Real.exp 3 :=
      mul_le_mul h (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le (by positivity)
    _ = (56 * Real.exp 3) / (q : ℝ) ^ 2 := by ring

/-- The logarithm of the product strictly above the real cutoff w. -/
noncomputable def tailLog (w a : ℝ) : ℝ :=
  ∑' n : ℕ, Real.log (OmFinal.gAll a (n + (⌊w⌋₊ + 1)))

/-- Absolute logarithmic tail, uniform in alpha. -/
theorem tailLog_bound (w a : ℝ) (hw : 3 ≤ w) (ha0 : 0 ≤ a) (ha3 : a < 3) :
    |tailLog w a| ≤ 112 / w ∧ |tailLog w a| ≤ 28 := by
  have hm3 : 3 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have hm3' : (3 : ℝ) ≤ (⌊w⌋₊ : ℝ) := by exact_mod_cast hm3
  have hs := (summable_nat_add_iff (f := fun q : ℕ => Real.log (OmFinal.gAll a q)) (⌊w⌋₊ + 1)).mpr (summable_log a ha0 ha3)
  have hpart (N : ℕ) : ∑ i ∈ range N,
      |Real.log (OmFinal.gAll a (i + (⌊w⌋₊ + 1)))| ≤ 112 / ((⌊w⌋₊ : ℝ) + 1) := by
    have hterm (i : ℕ) : |Real.log (OmFinal.gAll a (i + (⌊w⌋₊ + 1)))| ≤
        56 * (((i + (⌊w⌋₊ + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by
      unfold OmFinal.gAll
      split_ifs with h
      · exact log_gfac_bound a ha0 ha3 _ (by omega)
      · simp only [Real.log_one, abs_zero]; positivity
    have hsum : ∑ i ∈ range N, (((i + (⌊w⌋₊ + 1) : ℕ) : ℝ) ^ 2)⁻¹ ≤
        2 / ((⌊w⌋₊ : ℝ) + 1) := by
      convert (sum_Ioo_inv_sq_le ⌊w⌋₊ (N + (⌊w⌋₊ + 1)) :
        ∑ i ∈ Ioo ⌊w⌋₊ (N + (⌊w⌋₊ + 1)), ((i : ℝ) ^ 2)⁻¹ ≤
          2 / ((⌊w⌋₊ : ℝ) + 1)) using 1
      rw [show Ioo ⌊w⌋₊ (N + (⌊w⌋₊ + 1)) = Ico (⌊w⌋₊ + 1) (N + (⌊w⌋₊ + 1)) by
        ext q; simp only [mem_Ioo, mem_Ico]; omega, sum_Ico_eq_sum_range]
      simp [Nat.add_comm]
    calc ∑ i ∈ range N, |Real.log (OmFinal.gAll a (i + (⌊w⌋₊ + 1)))|
        ≤ ∑ i ∈ range N, 56 * (((i + (⌊w⌋₊ + 1) : ℕ) : ℝ) ^ 2)⁻¹ :=
          sum_le_sum (fun i _ => hterm i)
      _ = 56 * ∑ i ∈ range N, (((i + (⌊w⌋₊ + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ 56 * (2 / ((⌊w⌋₊ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 112 / ((⌊w⌋₊ : ℝ) + 1) := by ring
  have hb : |tailLog w a| ≤ 112 / ((⌊w⌋₊ : ℝ) + 1) := by
    have hnorm := hs.hasSum.norm_le_of_bounded hs.norm.hasSum (fun n => le_refl _)
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (Real.tsum_le_of_sum_range_le (fun n => abs_nonneg _) hpart)
  have hwfl : w < (⌊w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one w
  refine ⟨hb.trans ?_, hb.trans ?_⟩
  · exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hwfl.le
  · rw [div_le_iff₀ (by linarith : 0 < (⌊w⌋₊ : ℝ) + 1)]; nlinarith

/-- A finite initial product of gAll is exactly the frozen cutoff product. -/
theorem Gw_eq_prod (w a : ℝ) :
    OmegaSD.Gw w a = (2 : ℝ) ^ (1 - a) *
      ∏ q ∈ range (⌊w⌋₊ + 1), OmFinal.gAll a q := by
  unfold OmegaSD.Gw
  congr 1
  rw [show ((Icc 1 ⌊w⌋₊).filter (fun q : ℕ => q.Prime ∧ 2 < q)) =
      ((range (⌊w⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ 2 < q)) by
    ext q
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by omega, h3⟩
    · rintro ⟨h1, h2⟩
      have := h2.2
      exact ⟨⟨by omega, by omega⟩, h2⟩]
  rw [prod_filter]
  rfl

/-- The exact cutoff/tail identity, before estimating the exponential. -/
theorem G_eq_Gw_mul_exp (w a : ℝ) (ha0 : 0 ≤ a) (ha3 : a < 3) :
    OmFinal.G a = OmegaSD.Gw w a * Real.exp (tailLog w a) := by
  have hs := summable_log a ha0 ha3
  rw [OmFinal.G, ← Real.rexp_tsum_eq_tprod (gAll_pos a ha0 ha3) hs,
    ← Summable.sum_add_tsum_nat_add (⌊w⌋₊ + 1) hs, Real.exp_add,
    Real.exp_sum, Gw_eq_prod, tailLog]
  have hp : ∏ q ∈ range (⌊w⌋₊ + 1), Real.exp (Real.log (OmFinal.gAll a q)) =
      ∏ q ∈ range (⌊w⌋₊ + 1), OmFinal.gAll a q := by
    apply prod_congr rfl
    intro q _
    exact Real.exp_log (gAll_pos a ha0 ha3 q)
  rw [hp]
  ring

/-- The relative error has a single constant independent of alpha. -/
theorem Gw_sub_G_bound (w a : ℝ) (hw : 3 ≤ w) (ha0 : 0 ≤ a) (ha3 : a < 3) :
    |OmegaSD.Gw w a - OmFinal.G a| ≤ (112 * Real.exp 28) / w * OmFinal.G a := by
  have ht := tailLog_bound w a hw ha0 ha3
  have hid : OmegaSD.Gw w a = OmFinal.G a * Real.exp (-tailLog w a) := by
    rw [G_eq_Gw_mul_exp w a ha0 ha3, mul_assoc, ← Real.exp_add]
    simp
  rw [hid]
  have he := OmegaSDPf_Value.abs_exp_sub_one_le' (-tailLog w a)
  simp only [abs_neg] at he
  have he' : |Real.exp (-tailLog w a) - 1| ≤ 112 / w * Real.exp 28 :=
    he.trans (mul_le_mul ht.1 (Real.exp_le_exp.mpr ht.2) (Real.exp_pos _).le (by positivity))
  calc |OmFinal.G a * Real.exp (-tailLog w a) - OmFinal.G a|
      = OmFinal.G a * |Real.exp (-tailLog w a) - 1| := by
        rw [← mul_sub_one, abs_mul, abs_of_pos (G_pos a ha0 ha3)]
    _ ≤ OmFinal.G a * (112 / w * Real.exp 28) :=
        mul_le_mul_of_nonneg_left he' (G_pos a ha0 ha3).le
    _ = (112 * Real.exp 28) / w * OmFinal.G a := by ring

/-- The head through 3 has a fixed lower bound despite its pole at alpha = 3. -/
theorem Gw_three_lower (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a < 3) :
    (1 / 32 : ℝ) ≤ OmegaSD.Gw 3 a := by
  have htwo : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 - a) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (-2 : ℝ) ≤ 1 - a by linarith)
    norm_num [Real.rpow_neg, Real.rpow_natCast] at h ⊢
    exact h
  have hd : 0 < 1 - a / 3 := by linarith
  have hinv : (1 : ℝ) ≤ (1 - a / 3)⁻¹ := by
    rw [one_le_inv₀ hd]
    linarith
  have hpow : (1 / 4 : ℝ) ≤ (1 - 1 / 3 : ℝ) ^ a := by
    have h := Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 1 - 1 / 3)
      (by norm_num : (1 - 1 / 3 : ℝ) ≤ 1) (show a ≤ 3 by linarith)
    norm_num [Real.rpow_natCast] at h
    linarith
  have hc : (1 / 2 : ℝ) ≤ 1 - (1 - a) / ((3 : ℝ) - 1) ^ 2 := by
    norm_num
    linarith
  have hfac : (1 / 8 : ℝ) ≤ OmegaSD.gfac a 3 := by
    unfold OmegaSD.gfac
    push_cast
    have hp := mul_le_mul hinv hpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (by positivity)
    have hh := mul_le_mul hp hc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity)
    norm_num at hh ⊢
    exact hh
  have hg : OmegaSD.Gw 3 a = (2 : ℝ) ^ (1 - a) * OmegaSD.gfac a 3 := by
    rw [Gw_eq_prod]
    norm_num [OmFinal.gAll, prod_range_succ]
  rw [hg]
  have hh := mul_le_mul htwo hfac (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  norm_num at hh ⊢
  exact hh

/-- A universal positive lower bound, stronger than compact-by-compact positivity. -/
theorem G_lower (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a < 3) :
    Real.exp (-28) / 32 ≤ OmFinal.G a := by
  rw [G_eq_Gw_mul_exp 3 a ha0 ha3]
  have ht := (tailLog_bound 3 a (by norm_num) ha0 ha3).2
  have he : Real.exp (-28) ≤ Real.exp (tailLog 3 a) := by
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp ht).1]
  have h := mul_le_mul (Gw_three_lower a ha0 ha3) he
    (Real.exp_pos _).le (le_trans (by norm_num) (Gw_three_lower a ha0 ha3))
  convert h using 1; ring

/-- The exact identity with the tail indexed by all naturals (one off the tail primes). -/
theorem G_eq_Gw_mul_primeTail (w a : ℝ) (hw : 3 ≤ w) (ha0 : 0 ≤ a) (ha3 : a < 3) :
    OmFinal.G a = OmegaSD.Gw w a *
      ∏' q : ℕ, if q.Prime ∧ w < (q : ℝ) then OmegaSD.gfac a q else 1 := by
  classical
  let f : ℕ → ℝ := fun q => if q.Prime ∧ w < (q : ℝ) then OmegaSD.gfac a q else 1
  have hw0 : 0 ≤ w := by linarith
  have hm3 : 3 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have hf (n : ℕ) : f (n + (⌊w⌋₊ + 1)) = OmFinal.gAll a (n + (⌊w⌋₊ + 1)) := by
    have hn : w < ((n + (⌊w⌋₊ + 1) : ℕ) : ℝ) := (Nat.floor_lt hw0).mp (by omega)
    have hn2 : 2 < n + (⌊w⌋₊ + 1) := by omega
    simp only [f, OmFinal.gAll, hn, hn2, and_true]
  have hj : Function.Injective (fun n : ℕ => n + (⌊w⌋₊ + 1)) := by
    intro i j h
    exact Nat.add_right_cancel h
  have hs : Function.mulSupport f ⊆ Set.range (fun n : ℕ => n + (⌊w⌋₊ + 1)) := by
    intro q hq
    have hp : q.Prime ∧ w < (q : ℝ) := by
      by_contra hp
      exact hq (by simp [f, hp])
    have hqm := (Nat.floor_lt hw0).mpr hp.2
    refine ⟨q - (⌊w⌋₊ + 1), ?_⟩
    dsimp only
    omega
  have hslog : Summable (fun n : ℕ => Real.log (OmFinal.gAll a (n + (⌊w⌋₊ + 1)))) :=
    (summable_nat_add_iff (f := fun q : ℕ => Real.log (OmFinal.gAll a q)) (⌊w⌋₊ + 1)).mpr (summable_log a ha0 ha3)
  have he : Real.exp (tailLog w a) = ∏' q : ℕ, f q := by
    calc Real.exp (tailLog w a) = ∏' n : ℕ, OmFinal.gAll a (n + (⌊w⌋₊ + 1)) :=
        Real.rexp_tsum_eq_tprod (fun n => gAll_pos a ha0 ha3 _) hslog
      _ = ∏' q : ℕ, f q := by
        rw [← Function.Injective.tprod_eq (f := f) hj hs]
        exact tprod_congr (fun n => (hf n).symm)
  rw [G_eq_Gw_mul_exp w a ha0 ha3, he]

theorem G_eq_Gw_mul_primeSubtype (w a : ℝ) (hw : 3 ≤ w) (ha0 : 0 ≤ a) (ha3 : a < 3) :
    OmFinal.G a = OmegaSD.Gw w a *
      ∏' q : ↑{q : ℕ | q.Prime ∧ w < (q : ℝ)}, OmegaSD.gfac a q.val := by
  rw [G_eq_Gw_mul_primeTail w a hw ha0 ha3]
  congr 1
  calc (∏' q : ℕ, if q.Prime ∧ w < (q : ℝ) then OmegaSD.gfac a q else 1) =
      ∏' q : ℕ, {q : ℕ | q.Prime ∧ w < (q : ℝ)}.mulIndicator (OmegaSD.gfac a) q := by
        apply tprod_congr
        intro q
        by_cases hp : q.Prime ∧ w < (q : ℝ) <;> simp [Set.mulIndicator, hp]
    _ = ∏' q : ↑{q : ℕ | q.Prime ∧ w < (q : ℝ)}, OmegaSD.gfac a q.val :=
      (_root_.tprod_subtype {q : ℕ | q.Prime ∧ w < (q : ℝ)} (OmegaSD.gfac a)).symm

theorem gAll_two (a : ℝ) : OmFinal.gAll a 2 = 1 := by
  norm_num [OmFinal.gAll]

theorem gfac_three_endpoint : OmegaSD.gfac 3 3 = 0 := by
  norm_num [OmegaSD.gfac]


end OmFinalProducts1626
