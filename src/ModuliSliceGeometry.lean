import ModuliSieveCore

namespace ModuliSliceGeometry
open Finset ModuliPlan ModuliSieveCore

lemma mem_moduli {ν : ℤ} {N : ℕ} {κ x : ℝ} {h : ℕ}
    (hh : h ∈ moduli ν N κ x) :
    1 ≤ h ∧ phi N κ x / 2 < (h : ℝ) ∧ (h : ℝ) ≤ phi N κ x ∧
      Nat.Coprime h ν.natAbs ∧ Odd ((h : ℤ) + ν) := by
  have ht := Finset.mem_filter.mp hh
  have hb := Finset.mem_Icc.mp ht.1
  have hφ : 0 ≤ phi N κ x := by
    by_contra he
    have : ⌊phi N κ x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  exact ⟨hb.1, ht.2.1, (Nat.le_floor_iff hφ).mp hb.2, ht.2.2⟩

lemma sigma_eq (N : ℕ) (κ x : ℝ) :
    sigma N κ x = sigmaPrefix N κ x + wLast N κ x := by
  exact Fin.sum_univ_castSucc _

lemma geom15 (N : ℕ) : 15 * (∑ i : Fin N, (16 : ℝ) ^ i.val) = (16 : ℝ)^N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    nlinarith

lemma sigmaPrefix_le {N : ℕ} {κ x : ℝ} (hL : 0 ≤ Real.log x) :
    0 ≤ sigmaPrefix N κ x ∧ sigmaPrefix N κ x ≤ wLast N κ x / 15 := by
  have ht := Real.rpow_nonneg hL (k κ)
  have he : sigmaPrefix N κ x = Real.log x ^ k κ * ∑ i : Fin N, (16 : ℝ)^i.val := by
    simp only [sigmaPrefix, w, Fin.val_castSucc, Finset.mul_sum]
  have hw : wLast N κ x = Real.log x ^ k κ * (16 : ℝ)^N := rfl
  rw [he, hw]
  have hs := geom15 N
  constructor
  · exact mul_nonneg ht (Finset.sum_nonneg fun i _ => by positivity)
  · nlinarith

lemma prefix_bounds (N : ℕ) (κ x : ℝ) (a : Prefix N κ x) :
    0 < prefixProd N κ x a ∧
      Real.exp (sigmaPrefix N κ x) ≤ (prefixProd N κ x a : ℝ) ∧
      (prefixProd N κ x a : ℝ) ≤ Real.exp (2 * sigmaPrefix N κ x) := by
  have hmem (i : Fin N) := (ModuliAux.mem_band_iff 2 (w N κ x i.castSucc) (a i).val).mp (a i).property
  have ha : 0 < prefixProd N κ x a := by
    apply Finset.prod_pos
    intro i _
    exact (hmem i).1.pos
  refine ⟨ha, ?_, ?_⟩
  · unfold sigmaPrefix prefixProd
    rw [Real.exp_sum, Nat.cast_prod]
    apply Finset.prod_le_prod₀
    · intro i _; exact (Real.exp_pos _).le
    · intro i _; exact (hmem i).2.1.le
  · unfold sigmaPrefix prefixProd
    rw [Finset.mul_sum, Real.exp_sum, Nat.cast_prod]
    apply Finset.prod_le_prod₀
    · intro i _; exact Nat.cast_nonneg _
    · intro i _; exact (hmem i).2.2

lemma shifted_cast (ν : ℤ) (h a p : ℕ) :
    (shifted ν h a p : ℝ) = (a : ℝ) * p * h - ν := by
  simp [shifted]

lemma y1_le_y2 (ν : ℤ) {h a : ℕ} {x : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hx : 0 ≤ x) : y1 ν h a x ≤ y2 ν h a x := by
  unfold y1 y2
  apply div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma lastPrimes_iff {ν : ℤ} {N : ℕ} {κ x : ℝ} {h a : ℕ}
    (ha : 0 < a) (hh : 0 < h)
    (hlo : wLast N κ x ≤ Real.log (y1 ν h a x))
    (hy1 : 0 < y1 ν h a x)
    (hhi : Real.log (y2 ν h a x) ≤ 2 * wLast N κ x)
    (hy2 : 0 < y2 ν h a x) (p : ℕ) :
    p ∈ lastPrimes ν N κ x h a ↔ p.Prime ∧
      y1 ν h a x < (p : ℝ) ∧ (p : ℝ) ≤ y2 ν h a x := by
  have hah : (0 : ℝ) < (a : ℝ) * h := by positivity
  have he1 : x < (shifted ν h a p : ℝ) ↔ y1 ν h a x < (p : ℝ) := by
    rw [y1, div_lt_iff₀ hah, shifted_cast]
    constructor <;> intro ht <;> nlinarith
  have he2 : (shifted ν h a p : ℝ) ≤ 2*x ↔ (p : ℝ) ≤ y2 ν h a x := by
    rw [y2, le_div_iff₀ hah, shifted_cast]
    constructor <;> intro ht <;> nlinarith
  simp only [lastPrimes, Finset.mem_filter, ModuliAux.mem_band_iff, he1, he2]
  constructor
  · exact fun hp => ⟨hp.1.1, hp.2⟩
  · rintro ⟨hp, hloP, hhiP⟩
    refine ⟨⟨hp, ?_, ?_⟩, hloP, hhiP⟩
    · exact lt_of_le_of_lt (by simpa only [Real.exp_log hy1] using Real.exp_le_exp.mpr hlo) hloP
    · exact hhiP.trans (by simpa only [Real.exp_log hy2] using Real.exp_le_exp.mpr hhi)

/-- Explicit sufficient inequalities; no eventual or uniform claim is hidden here. -/
lemma slice_of_bounds {ν : ℤ} {N : ℕ} {κ x : ℝ} {h : ℕ}
    (a : Prefix N κ x) (hh : h ∈ moduli ν N κ x)
    (hx : 0 < x) (hν : 2 * (ν.natAbs : ℝ) ≤ x)
    (hL : 0 ≤ Real.log x)
    (hlo : Real.log 2 + wLast N κ x < (3/2 : ℝ)*wLast N κ x - sigmaPrefix N κ x/2)
    (hhi : Real.log 5 + (3/2 : ℝ)*wLast N κ x + (3/2 : ℝ)*sigmaPrefix N κ x ≤ 2*wLast N κ x)
    (hhν : (ν.natAbs : ℝ) < (h : ℝ)) :
    ModuliPlanPatch.SliceFacts ν N κ x h (prefixProd N κ x a) := by
  obtain ⟨hh1, hhlo, hhhi, _, _⟩ := mem_moduli hh
  obtain ⟨ha, hal, hau⟩ := prefix_bounds N κ x a
  let aa : ℕ := prefixProd N κ x a
  have har : (0 : ℝ) < aa := by exact_mod_cast ha
  have hhr : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hY := Real.exp_pos ((3/2 : ℝ)*sigma N κ x)
  have hY' : 0 < Y0 N κ x := hY
  have hνabs : |(ν : ℝ)| = (ν.natAbs : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_natCast] using
      congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs ν).symm
  have hνlo : -(ν.natAbs : ℝ) ≤ (ν : ℝ) := by rw [← hνabs]; exact neg_abs_le _
  have hνhi : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by rw [← hνabs]; exact le_abs_self _
  have hhlo' : x < 2 * Y0 N κ x * (h : ℝ) := by
    dsimp [phi] at hhlo
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2)] at hhlo
    have := (div_lt_iff₀ hY').mp hhlo
    nlinarith
  have hhhi' : Y0 N κ x * (h : ℝ) ≤ x := by
    simpa only [mul_comm] using (le_div_iff₀ hY').mp hhhi
  have hylo : Y0 N κ x / (2 * (aa : ℝ)) ≤ y1 ν h aa x := by
    rw [y1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hyhi : y2 ν h aa x ≤ 5 * Y0 N κ x / (aa : ℝ) := by
    rw [y2, div_le_div_iff₀ (by positivity) har]
    nlinarith
  have hel : Real.exp ((3/2 : ℝ)*wLast N κ x - sigmaPrefix N κ x/2) / 2 ≤ y1 ν h aa x := by
    calc
      _ = Y0 N κ x / (2 * Real.exp (2 * sigmaPrefix N κ x)) := by
        rw [Y0, sigma_eq, show (3/2 : ℝ) * (sigmaPrefix N κ x + wLast N κ x) =
          ((3/2 : ℝ)*wLast N κ x - sigmaPrefix N κ x/2) + 2*sigmaPrefix N κ x by ring,
          Real.exp_add]
        field_simp
        <;> ring
      _ ≤ Y0 N κ x / (2 * (aa : ℝ)) := by
        apply div_le_div_of_nonneg_left hY'.le (by positivity)
        exact mul_le_mul_of_nonneg_left hau (by norm_num)
      _ ≤ _ := hylo
  have heh : y2 ν h aa x ≤ 5 * Real.exp ((3/2 : ℝ)*wLast N κ x + (3/2 : ℝ)*sigmaPrefix N κ x) := by
    calc
      _ ≤ 5 * Y0 N κ x / (aa : ℝ) := hyhi
      _ ≤ 5 * Y0 N κ x / Real.exp (sigmaPrefix N κ x) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hal
      _ ≤ _ := by
        rw [Y0, sigma_eq, mul_div_assoc, ← Real.exp_sub]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        nlinarith [sigmaPrefix_le (N := N) (κ := κ) hL |>.1]
  have hy1pos : 0 < y1 ν h aa x := lt_of_lt_of_le (by positivity) hel
  have hy2pos : 0 < y2 ν h aa x := hy1pos.trans_le (y1_le_y2 ν ha (by omega) hx.le)
  have hw : wLast N κ x < Real.log (y1 ν h aa x) := by
    apply (Real.lt_log_iff_exp_lt hy1pos).mpr
    calc
      Real.exp (wLast N κ x) < Real.exp ((3/2 : ℝ)*wLast N κ x - sigmaPrefix N κ x/2) / 2 := by
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have := Real.exp_lt_exp.mpr hlo
        simpa [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm] using this
      _ ≤ _ := hel
  have hy1two : 2 ≤ y1 ν h aa x := by
    have hw0 : 0 ≤ wLast N κ x := by unfold wLast w; positivity
    have he : Real.log 2 < (3/2 : ℝ)*wLast N κ x - sigmaPrefix N κ x/2 := by linarith
    have he' := Real.exp_lt_exp.mpr he
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he'
    -- The explicit log-2 margin below is strengthened by the caller when needed.
    have hh2 : 2 ≤ Real.exp (wLast N κ x) := by
      have hs := sigmaPrefix_le (N := N) (κ := κ) hL
      have hl2 : Real.log 2 ≤ wLast N κ x := by
        have := (sigmaPrefix_le (N := N) (κ := κ) hL).1
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        linarith
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hl2
    exact hh2.trans ((Real.exp_le_exp.mpr hw.le).trans_eq (Real.exp_log hy1pos))
  have hylog : Real.log (y2 ν h aa x) ≤ 2*wLast N κ x := by
    apply (Real.log_le_iff_le_exp hy2pos).mpr
    calc
      _ ≤ 5 * Real.exp ((3/2 : ℝ)*wLast N κ x + (3/2 : ℝ)*sigmaPrefix N κ x) := heh
      _ = Real.exp (Real.log 5 + (3/2 : ℝ)*wLast N κ x + (3/2 : ℝ)*sigmaPrefix N κ x) := by
        rw [show Real.log 5 + (3/2 : ℝ)*wLast N κ x + (3/2 : ℝ)*sigmaPrefix N κ x =
          Real.log 5 + ((3/2 : ℝ)*wLast N κ x + (3/2 : ℝ)*sigmaPrefix N κ x) by ring]
        simp only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      _ ≤ _ := Real.exp_le_exp.mpr hhi
  refine ⟨ha, hy1two, hw.le, hylog, hylo, hyhi, ?_, ?_⟩
  · have haa : (1 : ℝ) ≤ aa := by exact_mod_cast (show 1 ≤ aa by exact ha)
    exact hhν.trans_le (by nlinarith)
  · exact lastPrimes_iff ha (by omega) hw.le hy1pos hylog hy2pos

end ModuliSliceGeometry
