import ModuliModelFinite1506

namespace ModuliModelSlice1506
open Finset ModuliPlan ModuliModelFinite1506

lemma dyadic_card_le {y v : ℝ} (hy : 2 ≤ y) (hv : 2*y-1 < v)
    (s : Finset ℕ) (hs : ∀ p : ℕ, p ∈ s ↔ p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ v) :
    Moduli.dyadicCount y ≤ s.card + 1 := by
  classical
  let t := (Icc 1 ⌊2*y⌋₊).filter fun p : ℕ => p.Prime ∧ y < (p : ℝ)
  have hmiss : ∀ p ∈ t \ s, 2*y-1 < (p : ℝ) ∧ (p : ℝ) ≤ 2*y := by
    intro p hp
    obtain ⟨hpt, hps⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpI, hpP, hpy⟩ := Finset.mem_filter.mp hpt
    have hpu := (Nat.le_floor_iff (by linarith : 0 ≤ 2*y)).mp (Finset.mem_Icc.mp hpI).2
    have hvp : v < (p : ℝ) := by
      by_contra hn
      exact hps ((hs p).mpr ⟨hpP, hpy, le_of_not_gt hn⟩)
    exact ⟨hv.trans hvp, hpu⟩
  have hcard : (t \ s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have hpr := hmiss p hp
    have hqr := hmiss q hq
    have hpq : (p : ℝ) < q + 1 := by linarith
    have hqp : (q : ℝ) < p + 1 := by linarith
    have hpqn : p < q+1 := by exact_mod_cast hpq
    have hqpn : q < p+1 := by exact_mod_cast hqp
    omega
  have hinter : (t ∩ s).card ≤ s.card := Finset.card_le_card Finset.inter_subset_right
  have heq := Finset.card_sdiff_add_card_inter t s
  change t.card ≤ _
  omega

lemma slice_gap {ν : ℤ} {N : ℕ} {κ x : ℝ} {h a : ℕ}
    (hf : ModuliPlanPatch.SliceFacts ν N κ x h a) :
    2*y1 ν h a x-1 < y2 ν h a x := by
  have habs := hf.2.2.2.2.2.2.1
  have hd : 0 < (a : ℝ)*h := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ ν.natAbs) habs
  have hν : (ν : ℝ) ≤ ν.natAbs := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact le_abs_self _
  have hy1 : y1 ν h a x * ((a : ℝ)*h) = x+ν := by
    unfold y1; exact div_mul_cancel₀ _ (ne_of_gt hd)
  have hy2 : y2 ν h a x * ((a : ℝ)*h) = 2*x+ν := by
    unfold y2; exact div_mul_cancel₀ _ (ne_of_gt hd)
  apply (mul_lt_mul_iff_left₀ hd).mp
  nlinarith

lemma X_lower {ν : ℤ} {N : ℕ} {κ x c : ℝ} {h a : ℕ}
    (hf : ModuliPlanPatch.SliceFacts ν N κ x h a)
    (hc : 0 < c) (hw : 0 < wLast N κ x)
    (hdy : c*y1 ν h a x / Real.log (y1 ν h a x) ≤ (Moduli.dyadicCount (y1 ν h a x) : ℝ))
    (hlarge : wLast N κ x ≤ c*y1 ν h a x/4) :
    c*y1 ν h a x/4 ≤ X ν N κ x h a := by
  have hy : 2 ≤ y1 ν h a x := hf.2.1
  have hypos : 0 < y1 ν h a x := by linarith
  have hgap := slice_gap hf
  have hyy : y1 ν h a x ≤ y2 ν h a x := by linarith
  have hlog : 0 < Real.log (y1 ν h a x) := Real.log_pos (by linarith)
  have hlogU : Real.log (y1 ν h a x) ≤ 2*wLast N κ x :=
    (Real.log_le_log hypos hyy).trans hf.2.2.2.1
  have hcard := dyadic_card_le hy hgap _ hf.2.2.2.2.2.2.2
  have hcardR : (Moduli.dyadicCount (y1 ν h a x) : ℝ) ≤ (lastPrimes ν N κ x h a).card + 1 := by exact_mod_cast hcard
  have hcdy := hdy.trans hcardR
  have hmul := mul_le_mul_of_nonneg_left hcdy hw.le
  have hcancel : c*y1 ν h a x/Real.log (y1 ν h a x) * Real.log (y1 ν h a x) = c*y1 ν h a x :=
    div_mul_cancel₀ _ (ne_of_gt hlog)
  have hquot : 0 ≤ c*y1 ν h a x/Real.log (y1 ν h a x) := by positivity
  have hprod := mul_le_mul_of_nonneg_left hlogU hquot
  have hcount := X_ge_count ν N κ x h a
  nlinarith

end ModuliModelSlice1506
