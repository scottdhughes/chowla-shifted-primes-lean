import ModuliLowPlan
import ModuliAuxDimension
import ModuliAuxSieve
import ModuliLowAux1533

/-! unit, part 1: the slice geometry of step (3) for the new start `w_1 = F log L`, stated with the
frozen plan's own definitions (`ModuliLowPlan`), and the facts that every band prime is large.
Adapted from the pack's `ModuliSliceGeometry` (old start) and n18 (`ModuliLowAux1536`), fresh namespace. -/

namespace SieveL1543Geom
open Finset Filter ModuliPlan ModuliLowPlan

lemma mem_moduliL {ν : ℤ} {N : ℕ} {F x : ℝ} {h : ℕ} (hh : h ∈ moduliL ν N F x) :
    1 ≤ h ∧ phiL N F x / 2 < (h : ℝ) ∧ (h : ℝ) ≤ phiL N F x ∧
      Nat.Coprime h ν.natAbs ∧ Odd ((h : ℤ) + ν) := by
  have ht := Finset.mem_filter.mp hh
  have hb := Finset.mem_Icc.mp ht.1
  have hφ : 0 ≤ phiL N F x := by
    by_contra he
    have : ⌊phiL N F x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  exact ⟨hb.1, ht.2.1, (Nat.le_floor_iff hφ).mp hb.2, ht.2.2⟩

/-- The sum over the prefix bands. -/
noncomputable def sigmaPre (N : ℕ) (F x : ℝ) : ℝ := ∑ i : Fin N, wL N F x i.castSucc

lemma sigmaL_eq (N : ℕ) (F x : ℝ) : sigmaL N F x = sigmaPre N F x + wLastL N F x := by
  unfold sigmaL sigmaPre wLastL
  exact Fin.sum_univ_castSucc _

lemma geom15 (N : ℕ) : 15 * (∑ i : Fin N, (16 : ℝ) ^ i.val) = (16 : ℝ)^N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    nlinarith

lemma wLastL_eq (N : ℕ) (F x : ℝ) : wLastL N F x = startL F x * (16 : ℝ) ^ N := by
  simp [wLastL, wL]

lemma sigmaPre_le {N : ℕ} {F x : ℝ} (hs : 0 ≤ startL F x) :
    0 ≤ sigmaPre N F x ∧ sigmaPre N F x ≤ wLastL N F x / 15 := by
  have he : sigmaPre N F x = startL F x * ∑ i : Fin N, (16 : ℝ)^i.val := by
    simp only [sigmaPre, wL, Fin.val_castSucc, Finset.mul_sum]
  rw [he, wLastL_eq]
  have hg := geom15 N
  constructor
  · exact mul_nonneg hs (Finset.sum_nonneg fun i _ => by positivity)
  · nlinarith

lemma start_le_wL {N : ℕ} {F x : ℝ} (hs : 0 ≤ startL F x) (i : Fin (N+1)) :
    startL F x ≤ wL N F x i := by
  unfold wL
  have : (1 : ℝ) ≤ (16 : ℝ) ^ i.val := one_le_pow₀ (by norm_num)
  nlinarith

lemma start_le_wLast {N : ℕ} {F x : ℝ} (hs : 0 ≤ startL F x) :
    startL F x ≤ wLastL N F x := start_le_wL hs _

/-- Every prime of a band `band 2 (wL N F x i)` exceeds `exp(startL F x)`. -/
lemma band_gt {N : ℕ} {F x : ℝ} (hs : 0 ≤ startL F x) {i : Fin (N+1)} {p : ℕ}
    (hp : p ∈ Moduli.band 2 (wL N F x i)) :
    p.Prime ∧ Real.exp (startL F x) < (p : ℝ) := by
  have hb := (ModuliAux.mem_band_iff _ _ p).mp hp
  exact ⟨hb.1, (Real.exp_le_exp.mpr (start_le_wL hs i)).trans_lt hb.2.1⟩

lemma small_not_dvd_large_prime {p q : ℕ} {z0 : ℝ}
    (hq : q.Prime) (hp : p.Prime) (hqz : (q : ℝ) < z0) (hpz : z0 < (p : ℝ)) : ¬ q ∣ p := by
  intro he
  have heq : q = p := (Nat.dvd_prime_two_le hp hq.two_le).mp he
  subst q
  linarith

lemma prefix_avoid {N : ℕ} {F x : ℝ} (a : PrefixL N F x) (hs : 0 ≤ startL F x) {q : ℕ}
    (hq : q.Prime) (hqz : (q : ℝ) < Real.exp (startL F x)) : ¬ q ∣ prefixProdL N F x a := by
  apply hq.coprime_iff_not_dvd.mp
  apply Nat.Coprime.prod_right
  intro i _
  have hp := band_gt hs (a i).property
  exact hq.coprime_iff_not_dvd.mpr (small_not_dvd_large_prime hq hp.1 hqz hp.2)

lemma last_gt {ν : ℤ} {N : ℕ} {F x : ℝ} {h a p : ℕ} (hs : 0 ≤ startL F x)
    (hp : p ∈ lastPrimesL ν N F x h a) :
    p.Prime ∧ Real.exp (startL F x) < (p : ℝ) :=
  band_gt (i := Fin.last N) hs (Finset.mem_filter.mp hp).1

lemma prefix_bounds (N : ℕ) (F x : ℝ) (a : PrefixL N F x) :
    0 < prefixProdL N F x a ∧
      Real.exp (sigmaPre N F x) ≤ (prefixProdL N F x a : ℝ) ∧
      (prefixProdL N F x a : ℝ) ≤ Real.exp (2 * sigmaPre N F x) := by
  have hmem (i : Fin N) :=
    (ModuliAux.mem_band_iff 2 (wL N F x i.castSucc) (a i).val).mp (a i).property
  have ha : 0 < prefixProdL N F x a := by
    apply Finset.prod_pos
    intro i _
    exact (hmem i).1.pos
  refine ⟨ha, ?_, ?_⟩
  · unfold sigmaPre prefixProdL
    rw [Real.exp_sum, Nat.cast_prod]
    apply Finset.prod_le_prod₀
    · intro i _; exact (Real.exp_pos _).le
    · intro i _; exact (hmem i).2.1.le
  · unfold sigmaPre prefixProdL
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

lemma lastPrimesL_iff {ν : ℤ} {N : ℕ} {F x : ℝ} {h a : ℕ}
    (ha : 0 < a) (hh : 0 < h)
    (hlo : wLastL N F x ≤ Real.log (y1 ν h a x))
    (hy1 : 0 < y1 ν h a x)
    (hhi : Real.log (y2 ν h a x) ≤ 2 * wLastL N F x)
    (hy2 : 0 < y2 ν h a x) (p : ℕ) :
    p ∈ lastPrimesL ν N F x h a ↔ p.Prime ∧
      y1 ν h a x < (p : ℝ) ∧ (p : ℝ) ≤ y2 ν h a x := by
  have hah : (0 : ℝ) < (a : ℝ) * h := by positivity
  have he1 : x < (shifted ν h a p : ℝ) ↔ y1 ν h a x < (p : ℝ) := by
    rw [y1, div_lt_iff₀ hah, shifted_cast]
    constructor <;> intro ht <;> nlinarith
  have he2 : (shifted ν h a p : ℝ) ≤ 2*x ↔ (p : ℝ) ≤ y2 ν h a x := by
    rw [y2, le_div_iff₀ hah, shifted_cast]
    constructor <;> intro ht <;> nlinarith
  simp only [lastPrimesL, Finset.mem_filter, ModuliAux.mem_band_iff, he1, he2]
  constructor
  · exact fun hp => ⟨hp.1.1, hp.2⟩
  · rintro ⟨hp, hloP, hhiP⟩
    refine ⟨⟨hp, ?_, ?_⟩, hloP, hhiP⟩
    · exact lt_of_le_of_lt (by simpa only [Real.exp_log hy1] using Real.exp_le_exp.mpr hlo) hloP
    · exact hhiP.trans (by simpa only [Real.exp_log hy2] using Real.exp_le_exp.mpr hhi)

/-- Explicit sufficient inequalities for the geometry of one `(h, a')`. -/
lemma slice_of_bounds {ν : ℤ} {N : ℕ} {F x : ℝ} {h : ℕ}
    (a : PrefixL N F x) (hh : h ∈ moduliL ν N F x)
    (hx : 0 < x) (hν : 2 * (ν.natAbs : ℝ) ≤ x)
    (hs0 : 0 ≤ startL F x)
    (hlo : Real.log 2 + wLastL N F x < (3/2 : ℝ)*wLastL N F x - sigmaPre N F x/2)
    (hhi : Real.log 5 + (3/2 : ℝ)*wLastL N F x + (3/2 : ℝ)*sigmaPre N F x ≤ 2*wLastL N F x)
    (hhν : (ν.natAbs : ℝ) < (h : ℝ)) :
    SliceL ν N F x h (prefixProdL N F x a) := by
  obtain ⟨hh1, hhlo, hhhi, _, _⟩ := mem_moduliL hh
  obtain ⟨ha, hal, hau⟩ := prefix_bounds N F x a
  have hsp := sigmaPre_le (N := N) hs0
  let aa : ℕ := prefixProdL N F x a
  have har : (0 : ℝ) < aa := by exact_mod_cast ha
  have hhr : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hY' : 0 < Y0L N F x := Real.exp_pos _
  have hνabs : |(ν : ℝ)| = (ν.natAbs : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_natCast] using
      congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs ν).symm
  have hνlo : -(ν.natAbs : ℝ) ≤ (ν : ℝ) := by rw [← hνabs]; exact neg_abs_le _
  have hνhi : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by rw [← hνabs]; exact le_abs_self _
  have hhlo' : x < 2 * Y0L N F x * (h : ℝ) := by
    dsimp [phiL] at hhlo
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2)] at hhlo
    have := (div_lt_iff₀ hY').mp hhlo
    nlinarith
  have hhhi' : Y0L N F x * (h : ℝ) ≤ x := by
    simpa only [mul_comm] using (le_div_iff₀ hY').mp hhhi
  have hylo : Y0L N F x / (2 * (aa : ℝ)) ≤ y1 ν h aa x := by
    rw [y1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hyhi : y2 ν h aa x ≤ 5 * Y0L N F x / (aa : ℝ) := by
    rw [y2, div_le_div_iff₀ (by positivity) har]
    nlinarith
  have hel : Real.exp ((3/2 : ℝ)*wLastL N F x - sigmaPre N F x/2) / 2 ≤ y1 ν h aa x := by
    calc
      _ = Y0L N F x / (2 * Real.exp (2 * sigmaPre N F x)) := by
        rw [Y0L, sigmaL_eq, show (3/2 : ℝ) * (sigmaPre N F x + wLastL N F x) =
          ((3/2 : ℝ)*wLastL N F x - sigmaPre N F x/2) + 2*sigmaPre N F x by ring,
          Real.exp_add]
        field_simp
      _ ≤ Y0L N F x / (2 * (aa : ℝ)) := by
        apply div_le_div_of_nonneg_left hY'.le (by positivity)
        exact mul_le_mul_of_nonneg_left hau (by norm_num)
      _ ≤ _ := hylo
  have heh : y2 ν h aa x ≤
      5 * Real.exp ((3/2 : ℝ)*wLastL N F x + (3/2 : ℝ)*sigmaPre N F x) := by
    calc
      _ ≤ 5 * Y0L N F x / (aa : ℝ) := hyhi
      _ ≤ 5 * Y0L N F x / Real.exp (sigmaPre N F x) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hal
      _ ≤ _ := by
        rw [Y0L, sigmaL_eq, mul_div_assoc, ← Real.exp_sub]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        nlinarith [hsp.1]
  have hy1pos : 0 < y1 ν h aa x := lt_of_lt_of_le (by positivity) hel
  have hy2pos : 0 < y2 ν h aa x := hy1pos.trans_le (y1_le_y2 ν ha (by omega) hx.le)
  have hw : wLastL N F x < Real.log (y1 ν h aa x) := by
    apply (Real.lt_log_iff_exp_lt hy1pos).mpr
    calc
      Real.exp (wLastL N F x) <
          Real.exp ((3/2 : ℝ)*wLastL N F x - sigmaPre N F x/2) / 2 := by
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have := Real.exp_lt_exp.mpr hlo
        simpa [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm] using this
      _ ≤ _ := hel
  have hy1two : 2 ≤ y1 ν h aa x := by
    have hl2 : Real.log 2 ≤ wLastL N F x := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      linarith [hsp.1]
    have hh2 : 2 ≤ Real.exp (wLastL N F x) := by
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hl2
    exact hh2.trans ((Real.exp_le_exp.mpr hw.le).trans_eq (Real.exp_log hy1pos))
  have hylog : Real.log (y2 ν h aa x) ≤ 2*wLastL N F x := by
    apply (Real.log_le_iff_le_exp hy2pos).mpr
    calc
      _ ≤ 5 * Real.exp ((3/2 : ℝ)*wLastL N F x + (3/2 : ℝ)*sigmaPre N F x) := heh
      _ = Real.exp (Real.log 5 + ((3/2 : ℝ)*wLastL N F x + (3/2 : ℝ)*sigmaPre N F x)) := by
        simp only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  refine ⟨ha, hy1two, hw.le, hylog, hylo, hyhi, ?_, ?_⟩
  · have haa : (1 : ℝ) ≤ aa := by exact_mod_cast (show 1 ≤ aa by exact ha)
    exact hhν.trans_le (by nlinarith)
  · exact lastPrimesL_iff ha (by omega) hw.le hy1pos hylog hy2pos

/-- `3/2 σ = δ log L`. -/
lemma sigmaL_closed (N : ℕ) (F x : ℝ) :
    (3/2 : ℝ) * sigmaL N F x = deltaL N F * Real.log (Real.log x) := by
  have hg := geom15 (N + 1)
  have he : sigmaL N F x = startL F x * ∑ i : Fin (N + 1), (16 : ℝ)^i.val := by
    simp only [sigmaL, wL, Finset.mul_sum]
  rw [he, deltaL, startL]
  have : (∑ i : Fin (N + 1), (16 : ℝ)^i.val) = ((16 : ℝ)^(N+1) - 1) / 15 := by
    rw [← hg]; ring
  rw [this]
  ring

lemma phiL_eq_scale (N : ℕ) (F : ℝ) {x : ℝ} (hx : 1 < x) :
    phiL N F x = ModuliLowAux1533.scale (deltaL N F) x := by
  unfold phiL ModuliLowAux1533.scale
  rw [ModuliLowAux1533.Y_eq_exp _ hx, Y0L, sigmaL_closed]

theorem phiL_tendsto (N : ℕ) (F : ℝ) : Tendsto (phiL N F) atTop atTop := by
  apply (ModuliLowAux1533.scale_tendsto (deltaL N F)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (phiL_eq_scale N F hx).symm

lemma loglog_tendsto : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem wLastL_tendsto (N : ℕ) {F : ℝ} (hF : 0 < F) :
    Tendsto (wLastL N F) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => startL F x) atTop atTop := by
    unfold startL
    exact loglog_tendsto.const_mul_atTop hF
  have h2 := h1.atTop_mul_const (by positivity : (0 : ℝ) < (16 : ℝ)^N)
  refine h2.congr' (Eventually.of_forall fun x => ?_)
  simp [wLastL_eq]

/-- The geometry of step (3) holds for every `h` of the height `x` and every prefix, for `x` large; the threshold
depends on `ν, N, F` only. -/
theorem slice_eventually (ν : ℤ) (N : ℕ) {F : ℝ} (hF : 0 < F) :
    ∀ᶠ x : ℝ in atTop, ∀ h ∈ moduliL ν N F x, ∀ a : PrefixL N F x,
      SliceL ν N F x h (prefixProdL N F x a) := by
  have hφ := (phiL_tendsto N F).eventually (eventually_gt_atTop (2 * (ν.natAbs : ℝ)))
  have hw := (wLastL_tendsto N hF).eventually
    (eventually_gt_atTop (10 * (|Real.log 2| + |Real.log 5| + 1)))
  have hs := loglog_tendsto.eventually (eventually_ge_atTop (0 : ℝ))
  filter_upwards [hφ, hw, hs, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (2 * (ν.natAbs : ℝ))] with x hφ hw hs hx hν
  intro h hh a
  have hs0 : 0 ≤ startL F x := mul_nonneg hF.le hs
  have hsp := sigmaPre_le (N := N) hs0
  have hm := mem_moduliL hh
  apply slice_of_bounds a hh hx hν hs0
  · nlinarith [le_abs_self (Real.log 2), abs_nonneg (Real.log 5)]
  · nlinarith [le_abs_self (Real.log 5), abs_nonneg (Real.log 2)]
  · linarith [hm.2.1]

end SieveL1543Geom
